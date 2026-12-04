//! The two encodings (design D5, ADR 0025), mirroring `lean/Metastrudel/Encoding.lean`:
//! the identity encoding `metastrudel/v1` (hashed into content ids) and the
//! storage encoding `0x01` (the canonical bytes of a stored version).

use crate::types::*;
use smol_str::SmolStr;

pub const STORAGE_VERSION: u8 = 0x01;

/// Why bytes were rejected.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct DecodeError(pub &'static str);

pub fn enc_id(out: &mut Vec<u8>, i: Id) {
    out.extend_from_slice(&i.0.to_be_bytes());
}

fn enc_len(out: &mut Vec<u8>, b: &[u8]) {
    out.extend_from_slice(&(b.len() as u32).to_be_bytes());
    out.extend_from_slice(b);
}

/// Identity bytes of a Value: a primitive tag (rank order) and the payload.
pub fn enc_value(out: &mut Vec<u8>, v: &Value) {
    match v {
        Value::Bool(b) => out.extend_from_slice(&[0, *b as u8]),
        Value::Int(i) => {
            out.push(1);
            out.extend_from_slice(&i.to_be_bytes())
        }
        Value::Dec(d) => {
            out.push(2);
            out.extend_from_slice(&d.mantissa.to_be_bytes());
            out.push(d.scale);
        }
        Value::Str(s) => {
            out.push(3);
            enc_len(out, s.as_bytes())
        }
        Value::Bytes(b) => {
            out.push(4);
            enc_len(out, b)
        }
        Value::Time(t) => {
            out.push(5);
            out.extend_from_slice(&t.to_be_bytes())
        }
        Value::Duration(d) => {
            out.push(6);
            out.extend_from_slice(&d.to_be_bytes())
        }
        Value::Iri(s) => {
            out.push(7);
            enc_len(out, s.as_bytes())
        }
    }
}

pub fn enc_term(out: &mut Vec<u8>, t: &Term) {
    match t {
        Term::Ref(i) => {
            out.push(0);
            enc_id(out, *i)
        }
        Term::Val(v) => {
            out.push(1);
            enc_value(out, v)
        }
    }
}

pub fn enc_interval(out: &mut Vec<u8>, i: &Interval) {
    out.extend_from_slice(&i.start.to_be_bytes());
    match i.end {
        None => out.push(0),
        Some(e) => {
            out.push(1);
            out.extend_from_slice(&e.to_be_bytes())
        }
    }
}

/// The canonical storage bytes of a version.
// @tg: implements:: [[openspec:kernel#Canonical byte encoding]]
pub fn encode(e: &Element) -> Vec<u8> {
    let mut out = vec![STORAGE_VERSION, if e.link.is_some() { 1 } else { 0 }];
    enc_id(&mut out, e.id);
    enc_id(&mut out, e.home);
    enc_id(&mut out, e.ty);
    enc_interval(&mut out, &e.valid);
    enc_interval(&mut out, &e.tx);
    if let Some((s, o)) = &e.link {
        enc_id(&mut out, *s);
        enc_term(&mut out, o);
    }
    out
}

/// A cursor over encoded bytes, for the fields of both encodings (and of the
/// codec wire format, which reuses them).
pub struct Reader<'a> {
    b: &'a [u8],
}

impl<'a> Reader<'a> {
    pub fn new(b: &'a [u8]) -> Reader<'a> {
        Reader { b }
    }
    /// The bytes not read yet.
    pub fn rest(&self) -> &'a [u8] {
        self.b
    }
    pub fn take(&mut self, n: usize) -> Result<&'a [u8], DecodeError> {
        if self.b.len() < n {
            return Err(DecodeError("truncated"));
        }
        let (h, t) = self.b.split_at(n);
        self.b = t;
        Ok(h)
    }
    pub fn byte(&mut self) -> Result<u8, DecodeError> {
        Ok(self.take(1)?[0])
    }
    pub fn id(&mut self) -> Result<Id, DecodeError> {
        Ok(Id(u128::from_be_bytes(self.take(16)?.try_into().unwrap())))
    }
    pub fn i64(&mut self) -> Result<i64, DecodeError> {
        Ok(i64::from_be_bytes(self.take(8)?.try_into().unwrap()))
    }
    pub fn len_bytes(&mut self) -> Result<&'a [u8], DecodeError> {
        let n = u32::from_be_bytes(self.take(4)?.try_into().unwrap()) as usize;
        self.take(n)
    }
    pub fn value(&mut self) -> Result<Value, DecodeError> {
        let v = match self.byte()? {
            0 => match self.byte()? {
                0 => Value::Bool(false),
                1 => Value::Bool(true),
                _ => return Err(DecodeError("bool")),
            },
            1 => Value::Int(self.i64()?),
            2 => {
                let m = i128::from_be_bytes(self.take(16)?.try_into().unwrap());
                Value::Dec(Dec {
                    mantissa: m,
                    scale: self.byte()?,
                })
            }
            3 => Value::Str(SmolStr::new(
                std::str::from_utf8(self.len_bytes()?).map_err(|_| DecodeError("utf-8"))?,
            )),
            4 => Value::Bytes(self.len_bytes()?.to_vec()),
            5 => Value::Time(self.i64()?),
            6 => Value::Duration(self.i64()?),
            7 => Value::Iri(SmolStr::new(
                std::str::from_utf8(self.len_bytes()?).map_err(|_| DecodeError("utf-8"))?,
            )),
            _ => return Err(DecodeError("value tag")),
        };
        if v.in_bounds() {
            Ok(v)
        } else {
            Err(DecodeError("value out of bounds"))
        }
    }
    pub fn term(&mut self) -> Result<Term, DecodeError> {
        match self.byte()? {
            0 => Ok(Term::Ref(self.id()?)),
            1 => Ok(Term::Val(self.value()?)),
            _ => Err(DecodeError("term tag")),
        }
    }
    pub fn interval(&mut self) -> Result<Interval, DecodeError> {
        let start = self.i64()?;
        let end = match self.byte()? {
            0 => None,
            1 => Some(self.i64()?),
            _ => return Err(DecodeError("interval end tag")),
        };
        Ok(Interval { start, end })
    }
}

/// Decode storage bytes. Anything that is not exactly a canonical encoding is
/// rejected: a subject without an object, trailing bytes, invalid UTF-8, a
/// non-normalised Dec, any value out of bounds.
// @tg: implements:: [[openspec:kernel#Canonical byte encoding]]
pub fn decode(b: &[u8]) -> Result<Element, DecodeError> {
    let mut r = Reader { b };
    if r.byte()? != STORAGE_VERSION {
        return Err(DecodeError("storage version"));
    }
    let shape = r.byte()?;
    let id = r.id()?;
    let home = r.id()?;
    let ty = r.id()?;
    let valid = r.interval()?;
    let tx = r.interval()?;
    let link = match shape {
        0 => None,
        1 => Some((r.id()?, r.term()?)),
        _ => return Err(DecodeError("shape tag")),
    };
    if !r.b.is_empty() {
        return Err(DecodeError("trailing bytes"));
    }
    Ok(Element {
        id,
        home,
        ty,
        link,
        valid,
        tx,
    })
}

/// CRC32C of `data`.
pub fn crc32c(data: &[u8]) -> u32 {
    let mut c = !0u32;
    for &b in data {
        c = CRC[((c ^ b as u32) & 0xFF) as usize] ^ (c >> 8);
    }
    !c
}


/* ---------- CRC32C (Castagnoli): the checksum of a durable store's primary records (design D5) ---------- */

const fn crc_table() -> [u32; 256] {
    let mut t = [0u32; 256];
    let mut i = 0;
    while i < 256 {
        let mut c = i as u32;
        let mut k = 0;
        while k < 8 {
            c = if c & 1 != 0 { 0x82F6_3B78 ^ (c >> 1) } else { c >> 1 };
            k += 1;
        }
        t[i] = c;
        i += 1;
    }
    t
}

static CRC: [u32; 256] = crc_table();


#[cfg(test)]
mod tests {
    use super::*;

    fn atom() -> Element {
        Element {
            id: Id(70000),
            home: Id(1),
            ty: Id(10),
            link: None,
            valid: Interval::from(5),
            tx: Interval::from(5),
        }
    }

    // @tg: verifies:: [[openspec:kernel#Element shapes#Atom round-trips with its fields]] {level: unit}
    #[test]
    fn atom_round_trips() {
        let e = Element {
            tx: Interval::new(5, Some(9)),
            ..atom()
        };
        assert_eq!(decode(&encode(&e)).unwrap(), e);
    }

    // @tg: verifies:: [[openspec:kernel#Element shapes#Bytes with a subject and no object are rejected]] {level: unit}
    #[test]
    fn subject_without_object_rejected() {
        let mut b = encode(&atom());
        b[1] = 1;
        enc_id(&mut b, Id(70000));
        assert!(decode(&b).is_err());
    }

    // @tg: verifies:: [[openspec:kernel#Canonical byte encoding#Non-canonical bytes rejected]] {level: unit}
    #[test]
    fn non_canonical_rejected() {
        let mut b = encode(&atom());
        b.push(0);
        assert!(decode(&b).is_err());
        let l = Element {
            link: Some((
                Id(70000),
                Term::Val(Value::Dec(Dec {
                    mantissa: 150,
                    scale: 2,
                })),
            )),
            ..atom()
        };
        assert!(decode(&encode(&l)).is_err());
        let mut s = encode(&Element {
            link: Some((Id(70000), Term::Val(Value::str("a")))),
            ..atom()
        });
        let n = s.len();
        s[n - 1] = 0xff;
        assert!(decode(&s).is_err());
    }
}
