import Rule110Cycle384

namespace Rule110GlobalDynamics

open Rule110Causal Rule110SpecCausal

/-- Away from the three literal defect sites, the wave equals its periodic background. -/
theorem wave_eq_phase_of_not_mem (i : Int) (h : i ≠ -1 ∧ i ≠ 1 ∧ i ≠ 2) :
    wave i = phase i := by
  simp [wave, h.1, h.2.1, h.2.2]

/-- One-step image phase: exact falsehood is residue three modulo four. -/
theorem phase_eq_false_iff (i : Int) : phase i = false ↔ i % 4 = 3 := by
  simp [phase]

/-- A short positive spatial translation cannot fix the travelling defect. -/
theorem no_wave_translation_at_least_two {q : Nat} (hlo : 3 ≤ q) (hhi : q < 128) :
    shift (2 * (q : Int)) wave ≠ wave := by
  intro heq
  by_cases hq2 : q = 2
  · subst q
    have hbad : wave (3 - 2 * (2 : Int)) ≠ wave 3 := by decide
    exact hbad (congrFun heq 3)
  have hq3 : 3 ≤ q := by omega
  have hp1 : phase (1 - 2 * (q : Int)) = false := by
    have ht : shift (2 * (q : Int)) wave 1 = phase (1 - 2 * (q : Int)) := by
      simp [shift, wave, show 1 - 2 * (q : Int) ≠ -1 by omega,
        show 1 - 2 * (q : Int) ≠ 1 by omega,
        show 1 - 2 * (q : Int) ≠ 2 by omega]
    exact ht.symm.trans (congrFun heq 1)
  have hp3 : phase (3 - 2 * (q : Int)) = false := by
    have ht : shift (2 * (q : Int)) wave 3 = phase (3 - 2 * (q : Int)) := by
      simp [shift, wave, show 3 - 2 * (q : Int) ≠ -1 by omega,
        show 3 - 2 * (q : Int) ≠ 1 by omega,
        show 3 - 2 * (q : Int) ≠ 2 by omega]
    exact ht.symm.trans (congrFun heq 3)
  have hm1 : (1 - 2 * (q : Int)) % 4 = 3 := (phase_eq_false_iff _).mp hp1
  have hm3 : (3 - 2 * (q : Int)) % 4 = 3 := (phase_eq_false_iff _).mp hp3
  have hmods : q % 4 = 0 ∨ q % 4 = 1 ∨ q % 4 = 2 ∨ q % 4 = 3 := by omega
  rcases hmods with h | h | h | h <;> omega


#check no_wave_translation_at_least_two
#print axioms no_wave_translation_at_least_two

end Rule110GlobalDynamics
