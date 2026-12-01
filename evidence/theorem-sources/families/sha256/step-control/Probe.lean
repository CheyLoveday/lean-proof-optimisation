import Submission

set_option maxHeartbeats 0
set_option maxRecDepth 4000000

/-- Unchanged accepted zip-free fast step, on the retained one-step finite case. -/
theorem probe_A : Submission.fastStepK (seedDigest 1680932249) =
    ⟨2249625677, 1460782022, 1119632691, 3225699223,
     2851872670, 2022324726, 49247955, 2272097644⟩ := rfl

#print axioms probe_A
#print axioms Submission.impl_correct
