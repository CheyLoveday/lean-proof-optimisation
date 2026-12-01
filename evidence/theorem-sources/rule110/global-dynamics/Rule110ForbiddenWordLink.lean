import Rule110ForbiddenWord
import Rule110ImageInvariant

/-!
# Link to the repository's existing `orphan01010` evidence

`Rule110GlobalDynamics.orphan01010` is literally the word `01010` = `word010 0` of
this development, and the existing `no_local_orphan_01010` is the `k = 1` case of
the universal automaton theorem.  Nothing here changes the repository files: they
are compiled read-only from this directory.
-/

open Rule110Predecessor

/-- The existing five-cell orphan is exactly `word010 0`. -/
theorem orphan01010_eq_word010 : Rule110GlobalDynamics.orphan01010 = word010 0 := rfl

/-- The repository's seven-cell local theorem, re-derived from the automaton
argument (no `2^7` case split). -/
theorem existing_no_local_orphan_01010 (a b c d e f g : Bool) :
    [rule110 a b c, rule110 b c d, rule110 c d e, rule110 d e f, rule110 e f g]
      ≠ Rule110GlobalDynamics.orphan01010 :=
  no_local_orphan_01010 a b c d e f g

/-- The repository's infinite-line statement, re-derived at arbitrary site `i`
from the same automaton argument. -/
theorem existing_evolve_no_orphan_01010 (t : Nat) (ht : 0 < t)
    (x : Rule110Causal.Row) (i : Int) :
    Rule110GlobalDynamics.fiveAt (Rule110Causal.evolve t x) i
      ≠ Rule110GlobalDynamics.orphan01010 := by
  obtain ⟨q, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt ht)
  have e1 : (i + 1) - 1 = i := by omega
  have e2 : (i + 2) - 1 = i + 1 := by omega
  have e3 : (i + 3) - 1 = i + 2 := by omega
  have e4 : (i + 4) - 1 = i + 3 := by omega
  have e5 : (i + 1) + 1 = i + 2 := by omega
  have e6 : (i + 2) + 1 = i + 3 := by omega
  have e7 : (i + 3) + 1 = i + 4 := by omega
  have e8 : (i + 4) + 1 = i + 5 := by omega
  simpa [Rule110GlobalDynamics.fiveAt, Rule110GlobalDynamics.orphan01010, word010,
    Rule110Causal.step, Rule110Causal.evolve, e1, e2, e3, e4, e5, e6, e7, e8] using
    (no_local_orphan_01010 (Rule110Causal.evolve q x (i - 1)) (Rule110Causal.evolve q x i)
      (Rule110Causal.evolve q x (i + 1)) (Rule110Causal.evolve q x (i + 2))
      (Rule110Causal.evolve q x (i + 3)) (Rule110Causal.evolve q x (i + 4))
      (Rule110Causal.evolve q x (i + 5)))

#print axioms existing_no_local_orphan_01010
#print axioms existing_evolve_no_orphan_01010
