import Rule110CyclicPredecessor

namespace CoupledState

/-- Overlapping pairs, with the left cell coming from the previous site. -/
def pairsOf {n : Nat} (x : Fin n → Bool) : Fin n → R110.Q :=
  fun i => (x (R110.cpred i), x i)

/-- One actual output label, needing exactly three source bits. -/
def label {n : Nat} (p : Fin n → R110.Q) (i : Fin n) : Bool :=
  rule110 (p i).1 (p i).2 (p (R110.csucc i)).2

/-- Form new adjacent pairs from the neighbouring labels. -/
def nextPairs {n : Nat} (p : Fin n → R110.Q) : Fin n → R110.Q :=
  fun i => (label p (R110.cpred i), label p i)

/-- The literal coupled forward update is the actual locked cyclic update. -/
theorem nextPairs_pairsOf {n : Nat} (x : Fin n → Bool) :
    nextPairs (pairsOf x) = pairsOf (R110.cycStep x) := by
  funext i
  rfl

/-- Merely projecting one component reproduces the original three-input
formula: no third bit or adjacency constraint becomes redundant. -/
theorem second_nextPairs {n : Nat} (p : Fin n → R110.Q) (i : Fin n) :
    (nextPairs p i).2 = rule110 (p i).1 (p i).2 (p (R110.csucc i)).2 := by
  rfl

/-- The row is recovered by orthogonal projection, with no loss of information. -/
theorem pairsOf_snd_injective {n : Nat} {x y : Fin n → Bool}
    (h : ∀ i, (pairsOf x i).2 = (pairsOf y i).2) : x = y := by
  funext i
  exact h i

/-- General projection is equally trivial: a single output bit is protected
from pairing for a reason, not a new macro law. -/
theorem label_pairsOf {n : Nat} (x : Fin n → Bool) (i : Fin n) :
    label (pairsOf x) i = R110.cycStep x i := by
  rfl

end CoupledState
