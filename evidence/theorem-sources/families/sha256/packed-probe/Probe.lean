import Submission

set_option maxHeartbeats 0
set_option maxRecDepth 4000000

namespace PackedProbe

/-- The eight digest words packed high-to-low in one 256-bit natural. -/
def ivPacked : Nat :=
  0x6a09e667bb67ae853c6ef372a54ff53a510e527f9b05688c1f83d9ab5be0cd19

/-- After `p >>> 32`, retain old a,b,c,e,f,g and clear the slots for new a,e. -/
def carryMask : Nat :=
  0x00000000ffffffffffffffffffffffff00000000ffffffffffffffffffffffff

def get32 (p shift : Nat) : Nat := (p >>> shift) &&& w32

/-- One SHA round using a single packed-Nat state rather than a Digest structure. -/
def roundPacked (p k w : Nat) : Nat :=
  let a := p >>> 224
  let b := get32 p 192
  let c := get32 p 160
  let d := get32 p 128
  let e := get32 p 96
  let f := get32 p 64
  let g := get32 p 32
  let h := get32 p 0
  let t1 := add32 h (add32 (bigSigma1 e) (add32 (ch e f g) (add32 k w)))
  let t2 := add32 (bigSigma0 a) (maj a b c)
  (((p >>> 32) &&& carryMask) ||| ((add32 d t1) <<< 96)) |||
    ((add32 t1 t2) <<< 224)

def roundsPacked : List Nat → List Nat → Nat → Nat
  | k :: ks, w :: ws, p => roundsPacked ks ws (roundPacked p k w)
  | _, _, p => p

/-- Same finite SHA step interface as fastStepK; no universal correctness proof is claimed. -/
def fastStepPacked (d : Digest) : Digest :=
  let p := roundsPacked K (Submission.fastSchedule d) ivPacked
  ⟨add32 iv.a (p >>> 224), add32 iv.b (get32 p 192),
   add32 iv.c (get32 p 160), add32 iv.d (get32 p 128),
   add32 iv.e (get32 p 96), add32 iv.f (get32 p 64),
   add32 iv.g (get32 p 32), add32 iv.h (get32 p 0)⟩

end PackedProbe

/-- Same source input and exactly the same finite result as probe_A. -/
theorem probe_B : PackedProbe.fastStepPacked (seedDigest 1680932249) =
    ⟨2249625677, 1460782022, 1119632691, 3225699223,
     2851872670, 2022324726, 49247955, 2272097644⟩ := rfl

#print axioms probe_B
#print axioms Submission.impl_correct
