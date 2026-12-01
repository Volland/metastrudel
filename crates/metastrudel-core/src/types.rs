//! Kernel types, mirroring `lean/Metastrudel/Kernel.lean` (names kept identical).

use smol_str::SmolStr;
use std::cmp::Ordering;

/// Microseconds since 1970-01-01T00:00:00Z (UTC).
pub type Timestamp = i64;

/// The smallest timestamp: the start of the prelude's and of timeless elements' valid interval.
pub const MIN_TIMESTAMP: Timestamp = i64::MIN;

/// An element id: 128 bits. Bit 127 tags hash-derived ids (ADR 0030);
/// `[0, 2^16)` is reserved (ADR 0020, ADR 0032).
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Default)]
pub struct Id(pub u128);

impl Id {
    pub const KIND_BIT: u128 = 1 << 127;
    pub const RESERVED_END: u128 = 1 << 16;
    /// Bit 127 is set: a content id or a key-link id.
    pub fn is_hashed(self) -> bool {
        self.0 & Self::KIND_BIT != 0
    }
    pub fn is_reserved(self) -> bool {
        self.0 < Self::RESERVED_END
    }
}

impl std::fmt::Debug for Id {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        write!(f, "#{:x}", self.0)
    }
}

/// A half-open interval `[start, end)`; `end = None` is open (∞).
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Debug)]
pub struct Interval {
    pub start: Timestamp,
    pub end: Option<Timestamp>,
}

impl Interval {
    pub const ALWAYS: Interval = Interval {
        start: MIN_TIMESTAMP,
        end: None,
    };
    pub fn from(t: Timestamp) -> Interval {
        Interval {
            start: t,
            end: None,
        }
    }
    pub fn new(start: Timestamp, end: Option<Timestamp>) -> Interval {
        Interval { start, end }
    }
    pub fn is_open(&self) -> bool {
        self.end.is_none()
    }
    pub fn contains(&self, t: Timestamp) -> bool {
        self.start <= t && self.end.is_none_or(|e| t < e)
    }
    /// Non-empty and not reversed.
    pub fn nonempty(&self) -> bool {
        self.end.is_none_or(|e| self.start < e)
    }
    /// `self ⊆ other`.
    pub fn sub(&self, other: &Interval) -> bool {
        other.start <= self.start
            && match (self.end, other.end) {
                (_, None) => true,
                (None, Some(_)) => false,
                (Some(a), Some(b)) => a <= b,
            }
    }
}

/// The eight primitives, in rank order (ADR 0009).
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Debug)]
pub enum Prim {
    Bool,
    Int,
    Dec,
    Str,
    Bytes,
    Time,
    Duration,
    Iri,
}

impl Prim {
    pub fn rank(self) -> u8 {
        self as u8
    }
}

/// A decimal `mantissa / 10^scale`. Held raw so that out-of-bounds values can
/// be represented and rejected as `malformed`; see [`Dec::in_bounds`].
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Debug)]
pub struct Dec {
    pub mantissa: i128,
    pub scale: u8,
}

impl Dec {
    /// The one form of `m / 10^s`: trailing zeros stripped while the scale is positive.
    pub fn new(m: i128, s: u8) -> Dec {
        let (mut m, mut s) = (m, s);
        while s > 0 && m % 10 == 0 {
            m /= 10;
            s -= 1;
        }
        Dec {
            mantissa: m,
            scale: s,
        }
    }
    /// `|m| < 2^96`, `scale ≤ 28`, normalised.
    pub fn in_bounds(&self) -> bool {
        self.mantissa.unsigned_abs() < (1u128 << 96)
            && self.scale <= 28
            && (self.scale == 0 || self.mantissa % 10 != 0)
    }
    pub fn to_decimal(&self) -> Option<rust_decimal::Decimal> {
        if self.in_bounds() {
            rust_decimal::Decimal::try_from_i128_with_scale(self.mantissa, self.scale as u32).ok()
        } else {
            None
        }
    }
    pub fn from_decimal(d: rust_decimal::Decimal) -> Dec {
        let d = d.normalize();
        Dec::new(d.mantissa(), d.scale() as u8)
    }
}

pub const MAX_LEN: usize = 1_048_576;

/// A Value of one of the eight closed primitives. `Str` and `Iri` compare bytewise.
#[derive(Clone, PartialEq, Eq, PartialOrd, Ord, Hash, Debug)]
pub enum Value {
    Bool(bool),
    Int(i64),
    Dec(Dec),
    Str(SmolStr),
    Bytes(Vec<u8>),
    Time(Timestamp),
    Duration(i64),
    Iri(SmolStr),
}

impl Value {
    pub fn prim(&self) -> Prim {
        match self {
            Value::Bool(_) => Prim::Bool,
            Value::Int(_) => Prim::Int,
            Value::Dec(_) => Prim::Dec,
            Value::Str(_) => Prim::Str,
            Value::Bytes(_) => Prim::Bytes,
            Value::Time(_) => Prim::Time,
            Value::Duration(_) => Prim::Duration,
            Value::Iri(_) => Prim::Iri,
        }
    }

    pub fn str(s: &str) -> Value {
        Value::Str(SmolStr::new(s))
    }

    pub fn dec(m: i128, s: u8) -> Value {
        Value::Dec(Dec::new(m, s))
    }

    /// The bounds of `kernel-invariants#^malformed`. `Int`, `Time` and
    /// `Duration` are bounded by their Rust type; `Str`/`Iri` are valid UTF-8 by type.
    // @tg: implements:: [[openspec:kernel#Primitive values]]
    pub fn in_bounds(&self) -> bool {
        match self {
            Value::Bool(_) | Value::Int(_) | Value::Time(_) | Value::Duration(_) => true,
            Value::Dec(d) => d.in_bounds(),
            Value::Str(s) => s.len() <= MAX_LEN,
            Value::Iri(s) => s.len() <= MAX_LEN && !s.is_empty(),
            Value::Bytes(b) => b.len() <= MAX_LEN,
        }
    }

    /// The specification order: by primitive rank, then by value (a Dec by
    /// its numeric value). This is the order of `Value.cmp` in Lean.
    pub fn cmp_spec(&self, other: &Value) -> Ordering {
        match self.prim().rank().cmp(&other.prim().rank()) {
            Ordering::Equal => {}
            o => return o,
        }
        match (self, other) {
            (Value::Bool(a), Value::Bool(b)) => a.cmp(b),
            (Value::Int(a), Value::Int(b))
            | (Value::Time(a), Value::Time(b))
            | (Value::Duration(a), Value::Duration(b)) => a.cmp(b),
            (Value::Dec(a), Value::Dec(b)) => match (a.to_decimal(), b.to_decimal()) {
                (Some(x), Some(y)) => x.cmp(&y),
                _ => a.cmp(b),
            },
            (Value::Str(a), Value::Str(b)) | (Value::Iri(a), Value::Iri(b)) => {
                a.as_bytes().cmp(b.as_bytes())
            }
            (Value::Bytes(a), Value::Bytes(b)) => a.cmp(b),
            _ => Ordering::Equal,
        }
    }
}

/// The object of a Link: an Element id or a Value.
#[derive(Clone, PartialEq, Eq, PartialOrd, Ord, Hash, Debug)]
pub enum Term {
    Ref(Id),
    Val(Value),
}

// @tg: implements:: [[openspec:store#Asserted elements carry no transaction interval]]
/// What a client asserts: no transaction interval, an optional valid interval.
#[derive(Clone, PartialEq, Eq, PartialOrd, Ord, Hash, Debug)]
pub struct NewElement {
    pub id: Id,
    pub home: Id,
    pub ty: Id,
    pub link: Option<(Id, Term)>,
    pub valid: Option<Interval>,
}

/// One stored version of an Element. `link: None` is an Atom; `Some((subject, object))`
/// is a Link, so a subject without an object cannot be built (ADR 0002).
// @tg: implements:: [[openspec:kernel#Element shapes]]
#[derive(Clone, PartialEq, Eq, PartialOrd, Ord, Hash, Debug)]
pub struct Element {
    pub id: Id,
    pub home: Id,
    pub ty: Id,
    pub link: Option<(Id, Term)>,
    pub valid: Interval,
    pub tx: Interval,
}

impl Element {
    pub fn is_atom(&self) -> bool {
        self.link.is_none()
    }
    pub fn is_link(&self) -> bool {
        self.link.is_some()
    }
    pub fn subject(&self) -> Option<Id> {
        self.link.as_ref().map(|(s, _)| *s)
    }
    pub fn object(&self) -> Option<&Term> {
        self.link.as_ref().map(|(_, o)| o)
    }
    pub fn object_ref(&self) -> Option<Id> {
        match &self.link {
            Some((_, Term::Ref(x))) => Some(*x),
            _ => None,
        }
    }
    /// Live: the transaction interval is open; valid time plays no part.
    // @tg: implements:: [[openspec:kernel#Versions and liveness]]
    pub fn live(&self) -> bool {
        self.tx.is_open()
    }
}

/// An as-of: a transaction time, or a transaction and a valid time.
/// `AsOf::Now` resolves when the view opens (design D2).
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub enum AsOf {
    Tx(Timestamp),
    Bitemporal { valid: Timestamp, tx: Timestamp },
    Now,
}

impl AsOf {
    // @tg: implements:: [[openspec:kernel#Commits preserve the past]]
    // @tg: implements:: [[openspec:store#Read views as of a time]]
    pub fn visible(&self, e: &Element) -> bool {
        match *self {
            AsOf::Tx(t) => e.tx.contains(t),
            AsOf::Bitemporal { valid, tx } => e.tx.contains(tx) && e.valid.contains(valid),
            AsOf::Now => e.live(),
        }
    }
}

#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub enum Shape {
    Atom,
    Link,
}

#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub enum TyFilter {
    Exact(Id),
    WithSubtypes(Id),
}

/// A scan pattern: any combination of six constraints. `member_of: None` scans the scope All.
#[derive(Clone, PartialEq, Eq, Hash, Debug, Default)]
pub struct ScanPattern {
    pub shape: Option<Shape>,
    pub home: Option<Id>,
    pub ty: Option<TyFilter>,
    pub subject: Option<Id>,
    pub object: Option<Term>,
    pub member_of: Option<Id>,
}

/// A scope: one context, or All (ADR 0028).
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub enum Scope {
    Ctx(Id),
    All,
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn value_bounds() {
        assert!(Value::Str(SmolStr::new("A".repeat(MAX_LEN))).in_bounds());
        assert!(!Value::Str(SmolStr::new("A".repeat(MAX_LEN + 1))).in_bounds());
        assert!(!Value::Iri(SmolStr::new("")).in_bounds());
        assert!(Value::Dec(Dec {
            mantissa: (1 << 96) - 1,
            scale: 28
        })
        .in_bounds());
        assert!(!Value::Dec(Dec {
            mantissa: 1 << 96,
            scale: 0
        })
        .in_bounds());
        assert!(!Value::Dec(Dec {
            mantissa: 1,
            scale: 29
        })
        .in_bounds());
        assert!(!Value::Dec(Dec {
            mantissa: 150,
            scale: 2
        })
        .in_bounds());
        assert!(!Value::Dec(Dec {
            mantissa: 0,
            scale: 1
        })
        .in_bounds());
        assert!(!Value::Bytes(vec![0; MAX_LEN + 1]).in_bounds());
    }

    // @tg: verifies:: [[openspec:kernel#Primitive values#Dec has one form]] {level: unit}
    #[test]
    fn dec_has_one_form() {
        assert_eq!(Value::dec(150, 2), Value::dec(15, 1));
        assert_eq!(
            Value::dec(0, 2),
            Value::Dec(Dec {
                mantissa: 0,
                scale: 0
            })
        );
        assert_eq!(
            Dec::from_decimal(rust_decimal::Decimal::new(150, 2)),
            Dec::new(15, 1)
        );
    }

    // @tg: verifies:: [[openspec:kernel#Primitive values#No cross-primitive equality]] {level: unit}
    #[test]
    fn no_cross_primitive_equality() {
        assert_ne!(Value::Int(1), Value::dec(10, 1));
        assert_eq!(Value::Int(1).cmp_spec(&Value::dec(10, 1)), Ordering::Less);
    }

    // @tg: verifies:: [[openspec:kernel#Primitive values#Ordering by primitive first]] {level: unit}
    #[test]
    fn ordering_by_primitive_first() {
        let mut vs = vec![
            Value::Iri(SmolStr::new("x")),
            Value::Duration(-1),
            Value::Time(0),
            Value::Bytes(vec![0]),
            Value::str("a"),
            Value::dec(-5, 0),
            Value::Int(9),
            Value::Bool(true),
            Value::Bool(false),
        ];
        vs.sort_by(|a, b| a.cmp_spec(b));
        let ranks: Vec<u8> = vs.iter().map(|v| v.prim().rank()).collect();
        assert_eq!(ranks, vec![0, 0, 1, 2, 3, 4, 5, 6, 7]);
        assert_eq!(vs[0], Value::Bool(false));
        assert_eq!(
            Value::dec(15, 1).cmp_spec(&Value::dec(2, 0)),
            Ordering::Less
        );
    }
}
