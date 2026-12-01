/-!
# BLAKE3 (hash mode)

A portable, pure-Lean BLAKE3, hash mode only (no keyed hash, no key
derivation, no extended output past 32 bytes). Written as a direct
transcription of the specification: chunks of 1024 bytes, blocks of 64,
seven rounds, and the left-heavy binary tree of chunk chaining values.

It is the content hash of the reference (design D4). It is checked against
the official BLAKE3 test vectors below, and the Rust side uses the `blake3`
crate, so any disagreement shows up in the first differential vector. No
property of the hash is assumed anywhere (ADR 0020).
-/
namespace Metastrudel.Blake3

def IV : Array UInt32 :=
  #[0x6A09E667, 0xBB67AE85, 0x3C6EF372, 0xA54FF53A, 0x510E527F, 0x9B05688C, 0x1F83D9AB, 0x5BE0CD19]

def msgPermutation : Array Nat := #[2, 6, 3, 10, 7, 0, 4, 13, 1, 11, 12, 5, 9, 14, 15, 8]

def CHUNK_START : UInt32 := 1
def CHUNK_END : UInt32 := 2
def PARENT : UInt32 := 4
def ROOT : UInt32 := 8

def chunkLen : Nat := 1024
def blockLen : Nat := 64

@[inline] def rotr (x : UInt32) (n : UInt32) : UInt32 := (x >>> n) ||| (x <<< (32 - n))

def g (s : Array UInt32) (a b c d : Nat) (mx my : UInt32) : Array UInt32 := Id.run do
  let mut s := s
  s := s.set! a (s[a]! + s[b]! + mx)
  s := s.set! d (rotr (s[d]! ^^^ s[a]!) 16)
  s := s.set! c (s[c]! + s[d]!)
  s := s.set! b (rotr (s[b]! ^^^ s[c]!) 12)
  s := s.set! a (s[a]! + s[b]! + my)
  s := s.set! d (rotr (s[d]! ^^^ s[a]!) 8)
  s := s.set! c (s[c]! + s[d]!)
  s := s.set! b (rotr (s[b]! ^^^ s[c]!) 7)
  return s

def round (s : Array UInt32) (m : Array UInt32) : Array UInt32 :=
  let s := g s 0 4 8 12 m[0]! m[1]!
  let s := g s 1 5 9 13 m[2]! m[3]!
  let s := g s 2 6 10 14 m[4]! m[5]!
  let s := g s 3 7 11 15 m[6]! m[7]!
  let s := g s 0 5 10 15 m[8]! m[9]!
  let s := g s 1 6 11 12 m[10]! m[11]!
  let s := g s 2 7 8 13 m[12]! m[13]!
  g s 3 4 9 14 m[14]! m[15]!

def permute (m : Array UInt32) : Array UInt32 := msgPermutation.map fun i => m[i]!

/-- The compression function; returns the full 16-word state. -/
def compress (cv : Array UInt32) (m : Array UInt32) (counter : Nat) (len : Nat) (flags : UInt32) :
    Array UInt32 := Id.run do
  let mut s : Array UInt32 := cv ++ IV.extract 0 4 ++
    #[UInt32.ofNat (counter % 2 ^ 32), UInt32.ofNat (counter / 2 ^ 32 % 2 ^ 32), UInt32.ofNat len, flags]
  let mut m := m
  for i in [0:7] do
    s := round s m
    if i < 6 then m := permute m
  let mut out := s
  for i in [0:8] do
    out := out.set! i (s[i]! ^^^ s[i + 8]!)
    out := out.set! (i + 8) (s[i + 8]! ^^^ cv[i]!)
  return out

/-- Sixteen little-endian words of a block, zero-padded to 64 bytes. -/
def words (b : List UInt8) : Array UInt32 :=
  let b := (b ++ List.replicate (blockLen - b.length) 0).toArray
  (Array.range 16).map fun (i : Nat) =>
    let w (k : Nat) : UInt32 := (b[4 * i + k]! : UInt8).toUInt32
    w 0 ||| (w 1 <<< 8) ||| (w 2 <<< 16) ||| (w 3 <<< 24)

/-- Split into pieces of `n` bytes (structural on the fuel `k`). -/
def splitN (n : Nat) : Nat → List UInt8 → List (List UInt8)
  | 0, _ => []
  | _, [] => []
  | k + 1, l => l.take n :: splitN n k (l.drop n)

/-- The input of one compression. -/
structure Node where
  cv : Array UInt32
  block : Array UInt32
  counter : Nat
  len : Nat
  flags : UInt32
  deriving Inhabited

def Node.chainingValue (n : Node) : Array UInt32 :=
  (compress n.cv n.block n.counter n.len n.flags).extract 0 8

def Node.rootBytes (n : Node) : List UInt8 :=
  let s := compress n.cv n.block n.counter n.len (n.flags ||| ROOT)
  (s.extract 0 8).toList.flatMap fun (w : UInt32) =>
    [w.toUInt8, (w >>> 8).toUInt8, (w >>> 16).toUInt8, (w >>> 24).toUInt8]

/-- The last compression of chunk `idx`, with every earlier block applied. -/
def chunkNode (idx : Nat) (chunk : List UInt8) : Node :=
  let blocks := match splitN blockLen chunk.length chunk with
    | [] => [[]]
    | bs => bs
  let rec go (cv : Array UInt32) (first : Bool) : List (List UInt8) → Node
    | [] => ⟨cv, words [], idx, 0, CHUNK_END⟩
    | [b] => ⟨cv, words b, idx, b.length, (if first then CHUNK_START else 0) ||| CHUNK_END⟩
    | b :: bs =>
      let n : Node := ⟨cv, words b, idx, b.length, if first then CHUNK_START else 0⟩
      go n.chainingValue false bs
  go IV true blocks

def parentNode (l r : Array UInt32) : Node := ⟨IV, l ++ r, 0, blockLen, PARENT⟩

/-- Largest power of two strictly below `n` (for `n ≥ 2`). -/
def pow2Below (n : Nat) : Nat := Id.run do
  let mut p := 1
  for _ in [0:n] do
    if 2 * p < n then p := 2 * p
  return p

/-- The node at the top of a subtree of `n` chunks starting at `lo`
(left-heavy: the left subtree has the largest power of two below `n`).
Structural on the fuel. -/
def treeNode (chunks : Array Node) : Nat → Nat → Nat → Node
  | 0, lo, _ => chunks[lo]!
  | fuel + 1, lo, n =>
    if n ≤ 1 then chunks[lo]!
    else
      let l := pow2Below n
      parentNode (treeNode chunks fuel lo l).chainingValue (treeNode chunks fuel (lo + l) (n - l)).chainingValue

/-- BLAKE3 hash of `input`, 32 bytes. -/
def hash (input : List UInt8) : List UInt8 :=
  let pieces := match splitN chunkLen input.length input with
    | [] => [[]]
    | ps => ps
  let chunks := (pieces.zipIdx.map fun (c, i) => chunkNode i c).toArray
  (treeNode chunks chunks.size 0 chunks.size).rootBytes

def toHex (b : List UInt8) : String :=
  String.join (b.map fun x =>
    let d := Nat.toDigits 16 x.toNat
    String.ofList (if d.length < 2 then '0' :: d else d))

/-- The input of the official test vectors: `0, 1, …, 250, 0, 1, …`. -/
def testInput (n : Nat) : List UInt8 := (List.range n).map fun i => UInt8.ofNat (i % 251)

/-! Official BLAKE3 test vectors (BLAKE3-team/BLAKE3 test_vectors.json, hash mode, first 32 bytes). -/
#guard toHex (hash (testInput 0)) == "af1349b9f5f9a1a6a0404dea36dcc9499bcb25c9adc112b7cc9a93cae41f3262"
#guard toHex (hash (testInput 1)) == "2d3adedff11b61f14c886e35afa036736dcd87a74d27b5c1510225d0f592e213"
#guard toHex (hash (testInput 2)) == "7b7015bb92cf0b318037702a6cdd81dee41224f734684c2c122cd6359cb1ee63"
#guard toHex (hash (testInput 3)) == "e1be4d7a8ab5560aa4199eea339849ba8e293d55ca0a81006726d184519e647f"
#guard toHex (hash (testInput 4)) == "f30f5ab28fe047904037f77b6da4fea1e27241c5d132638d8bedce9d40494f32"
#guard toHex (hash (testInput 5)) == "b40b44dfd97e7a84a996a91af8b85188c66c126940ba7aad2e7ae6b385402aa2"
#guard toHex (hash (testInput 6)) == "06c4e8ffb6872fad96f9aaca5eee1553eb62aed0ad7198cef42e87f6a616c844"
#guard toHex (hash (testInput 7)) == "3f8770f387faad08faa9d8414e9f449ac68e6ff0417f673f602a646a891419fe"
#guard toHex (hash (testInput 8)) == "2351207d04fc16ade43ccab08600939c7c1fa70a5c0aaca76063d04c3228eaeb"
#guard toHex (hash (testInput 63)) == "e9bc37a594daad83be9470df7f7b3798297c3d834ce80ba85d6e207627b7db7b"
#guard toHex (hash (testInput 64)) == "4eed7141ea4a5cd4b788606bd23f46e212af9cacebacdc7d1f4c6dc7f2511b98"
#guard toHex (hash (testInput 65)) == "de1e5fa0be70df6d2be8fffd0e99ceaa8eb6e8c93a63f2d8d1c30ecb6b263dee"
#guard toHex (hash (testInput 127)) == "d81293fda863f008c09e92fc382a81f5a0b4a1251cba1634016a0f86a6bd640d"
#guard toHex (hash (testInput 128)) == "f17e570564b26578c33bb7f44643f539624b05df1a76c81f30acd548c44b45ef"
#guard toHex (hash (testInput 129)) == "683aaae9f3c5ba37eaaf072aed0f9e30bac0865137bae68b1fde4ca2aebdcb12"
#guard toHex (hash (testInput 1023)) == "10108970eeda3eb932baac1428c7a2163b0e924c9a9e25b35bba72b28f70bd11"
#guard toHex (hash (testInput 1024)) == "42214739f095a406f3fc83deb889744ac00df831c10daa55189b5d121c855af7"
#guard toHex (hash (testInput 1025)) == "d00278ae47eb27b34faecf67b4fe263f82d5412916c1ffd97c8cb7fb814b8444"
#guard toHex (hash (testInput 2048)) == "e776b6028c7cd22a4d0ba182a8bf62205d2ef576467e838ed6f2529b85fba24a"
#guard toHex (hash (testInput 2049)) == "5f4d72f40d7a5f82b15ca2b2e44b1de3c2ef86c426c95c1af0b6879522563030"
#guard toHex (hash (testInput 3072)) == "b98cb0ff3623be03326b373de6b9095218513e64f1ee2edd2525c7ad1e5cffd2"
#guard toHex (hash (testInput 3073)) == "7124b49501012f81cc7f11ca069ec9226cecb8a2c850cfe644e327d22d3e1cd3"
#guard toHex (hash (testInput 4096)) == "015094013f57a5277b59d8475c0501042c0b642e531b0a1c8f58d2163229e969"
#guard toHex (hash (testInput 4097)) == "9b4052b38f1c5fc8b1f9ff7ac7b27cd242487b3d890d15c96a1c25b8aa0fb995"
#guard toHex (hash (testInput 5120)) == "9cadc15fed8b5d854562b26a9536d9707cadeda9b143978f319ab34230535833"
#guard toHex (hash (testInput 5121)) == "628bd2cb2004694adaab7bbd778a25df25c47b9d4155a55f8fbd79f2fe154cff"
#guard toHex (hash (testInput 6144)) == "3e2e5b74e048f3add6d21faab3f83aa44d3b2278afb83b80b3c35164ebeca205"
#guard toHex (hash (testInput 6145)) == "f1323a8631446cc50536a9f705ee5cb619424d46887f3c376c695b70e0f0507f"
#guard toHex (hash (testInput 7168)) == "61da957ec2499a95d6b8023e2b0e604ec7f6b50e80a9678b89d2628e99ada77a"
#guard toHex (hash (testInput 7169)) == "a003fc7a51754a9b3c7fae0367ab3d782dccf28855a03d435f8cfe74605e7817"
#guard toHex (hash (testInput 8192)) == "aae792484c8efe4f19e2ca7d371d8c467ffb10748d8a5a1ae579948f718a2a63"
#guard toHex (hash (testInput 8193)) == "bab6c09cb8ce8cf459261398d2e7aef35700bf488116ceb94a36d0f5f1b7bc3b"
#guard toHex (hash (testInput 16384)) == "f875d6646de28985646f34ee13be9a576fd515f76b5b0a26bb324735041ddde4"
#guard toHex (hash (testInput 31744)) == "62b6960e1a44bcc1eb1a611a8d6235b6b4b78f32e7abc4fb4c6cdcce94895c47"
#guard toHex (hash (testInput 102400)) == "bc3e3d41a1146b069abffad3c0d44860cf664390afce4d9661f7902e7943e085"

end Metastrudel.Blake3
