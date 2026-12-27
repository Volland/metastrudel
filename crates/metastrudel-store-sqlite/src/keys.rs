//! Key and record encodings of design D5, the same bytes as the redb store's:
//! fixed-width big-endian fields, so byte order is tuple order; timestamps
//! with the sign bit flipped.
use metastrudel_core::*;

pub const ID: usize = 16;
pub const TS: usize = 8;

pub fn ts(t: Timestamp) -> [u8; TS] {
    ((t as u64) ^ (1 << 63)).to_be_bytes()
}

pub fn read_ts(b: &[u8]) -> Timestamp {
    (u64::from_be_bytes(b[..TS].try_into().unwrap()) ^ (1 << 63)) as i64
}

pub fn id(i: Id) -> [u8; ID] {
    i.0.to_be_bytes()
}

pub fn read_id(b: &[u8]) -> Id {
    Id(u128::from_be_bytes(b[..ID].try_into().unwrap()))
}

/// A key built from parts.
#[derive(Default)]
pub struct K(pub Vec<u8>);

impl K {
    pub fn new() -> K {
        K(Vec::with_capacity(64))
    }
    pub fn id(mut self, i: Id) -> K {
        self.0.extend_from_slice(&id(i));
        self
    }
    pub fn ts(mut self, t: Timestamp) -> K {
        self.0.extend_from_slice(&ts(t));
        self
    }
    pub fn byte(mut self, b: u8) -> K {
        self.0.push(b);
        self
    }
    /// A term, length-prefixed so that an object's keys share one prefix.
    pub fn term(mut self, t: &Term) -> K {
        let mut enc = Vec::new();
        metastrudel_core::codec::enc_term(&mut enc, t);
        self.0.extend_from_slice(&(enc.len() as u32).to_be_bytes());
        self.0.extend_from_slice(&enc);
        self
    }
    pub fn done(self) -> Vec<u8> {
        self.0
    }
}

/// The primary key of a version.
pub fn version(i: Id, start: Timestamp) -> Vec<u8> {
    K::new().id(i).ts(start).done()
}

/// The (id, tx start) at the end of an index key.
pub fn tail(k: &[u8]) -> (Id, Timestamp) {
    let n = k.len();
    (read_id(&k[n - ID - TS..n - TS]), read_ts(&k[n - TS..]))
}

pub fn spo(s: Id, ty: Id, i: Id, start: Timestamp) -> Vec<u8> {
    K::new().id(s).id(ty).id(i).ts(start).done()
}

pub fn ops(o: &Term, ty: Id, s: Id, i: Id, start: Timestamp) -> Vec<u8> {
    K::new().term(o).id(ty).id(s).id(i).ts(start).done()
}

pub fn by_home(h: Id, ty: Id, i: Id, start: Timestamp) -> Vec<u8> {
    K::new().id(h).id(ty).id(i).ts(start).done()
}

pub fn by_type(ty: Id, i: Id, start: Timestamp) -> Vec<u8> {
    K::new().id(ty).id(i).ts(start).done()
}

pub fn members(ctx: Id, member: Id, row: Id, start: Timestamp) -> Vec<u8> {
    K::new().id(ctx).id(member).id(row).ts(start).done()
}

/// The prefix of the `members` rows that make `member` a member of `ctx`.
pub fn members_of(ctx: Id, member: Id) -> Vec<u8> {
    K::new().id(ctx).id(member).done()
}

pub fn kind_byte(k: EventKind) -> u8 {
    match k {
        EventKind::Retract => 0,
        EventKind::Assert => 1,
    }
}

pub fn by_tx(t: Timestamp, k: EventKind, i: Id, start: Timestamp) -> Vec<u8> {
    K::new().ts(t).byte(kind_byte(k)).id(i).ts(start).done()
}

pub fn read_by_tx(k: &[u8]) -> (Timestamp, EventKind, Id, Timestamp) {
    let kind = if k[TS] == 0 { EventKind::Retract } else { EventKind::Assert };
    let (i, start) = tail(k);
    (read_ts(k), kind, i, start)
}

/// The record of a version: its canonical storage bytes, then their CRC32C.
pub fn record(e: &Element) -> Vec<u8> {
    let mut b = metastrudel_core::codec::encode(e);
    let c = metastrudel_core::codec::crc32c(&b);
    b.extend_from_slice(&c.to_be_bytes());
    b
}

/// Decode a record, checking its checksum and that it is the version its key names.
// @tg: implements:: [[openspec:persistence#Corruption is detected]]
pub fn read_record(key: (Id, Timestamp), b: &[u8]) -> Result<Element, StoreError> {
    let bad = || StoreError::Corrupt { id: key.0, tx_start: key.1 };
    if b.len() < 4 {
        return Err(bad());
    }
    let (body, crc) = b.split_at(b.len() - 4);
    if metastrudel_core::codec::crc32c(body).to_be_bytes() != crc {
        return Err(bad());
    }
    let e = metastrudel_core::codec::decode(body).map_err(|_| bad())?;
    if (e.id, e.tx.start) != key {
        return Err(bad());
    }
    Ok(e)
}

/// The smallest key after every key with prefix `p` (for a range end), or
/// `None` when `p` is all 0xFF.
pub fn prefix_end(p: &[u8]) -> Option<Vec<u8>> {
    let mut e = p.to_vec();
    while let Some(last) = e.pop() {
        if last < 0xFF {
            e.push(last + 1);
            return Some(e);
        }
    }
    None
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn timestamps_sort_as_numbers() {
        let ts_: Vec<Timestamp> = vec![i64::MIN, -5, -1, 0, 1, 7, i64::MAX];
        let mut keys: Vec<_> = ts_.iter().map(|&t| ts(t)).collect();
        keys.sort();
        assert_eq!(keys.iter().map(|k| read_ts(k)).collect::<Vec<_>>(), ts_);
    }

    #[test]
    fn retract_sorts_before_assert() {
        assert!(by_tx(5, EventKind::Retract, Id(9), 1) < by_tx(5, EventKind::Assert, Id(1), 1));
        assert_eq!(read_by_tx(&by_tx(5, EventKind::Retract, Id(9), 1)), (5, EventKind::Retract, Id(9), 1));
    }
}
