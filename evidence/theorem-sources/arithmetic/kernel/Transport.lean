/-
Arithmetic-compression research support; not a Submission.lean candidate.
Generic proofs deliberately keep concrete arithmetic opaque during induction.
The repository already has an unconditional map_iter theorem. This module
supplies invariant-restricted and decoded forms for the new handoff.
-/

namespace R110Compression

universe u v w

def iter {α : Type u} (f : α → α) (n : Nat) (x : α) : α :=
  Nat.rec (motive := fun _ => α) x (fun _ acc => f acc) n

theorem iter_zero {α : Type u} (f : α → α) (x : α) :
    iter f 0 x = x := rfl

theorem iter_succ {α : Type u} (f : α → α) (n : Nat) (x : α) :
    iter f (n + 1) x = f (iter f n x) := rfl

theorem iter_preserves {α : Type u} (f : α → α) (P : α → Prop)
    (closed : ∀ x, P x → P (f x)) (n : Nat) (x : α) (hx : P x) :
    P (iter f n x) := by
  induction n with
  | zero => exact hx
  | succ n ih => exact closed (iter f n x) ih

theorem map_iter_on {α : Type u} {β : Type v}
    (f : α → α) (g : β → β) (encode : α → β) (P : α → Prop)
    (closed : ∀ x, P x → P (f x))
    (step_ok : ∀ x, P x → encode (f x) = g (encode x))
    (n : Nat) (x : α) (hx : P x) :
    encode (iter f n x) = iter g n (encode x) := by
  induction n with
  | zero => rfl
  | succ n ih =>
      change encode (f (iter f n x)) = g (iter g n (encode x))
      rw [step_ok _ (iter_preserves f P closed n x hx), ih]

theorem decode_iter_on {α : Type u} {β : Type v}
    (f : α → α) (g : β → β) (encode : α → β) (decode : β → α)
    (P : α → Prop) (closed : ∀ x, P x → P (f x))
    (step_ok : ∀ x, P x → encode (f x) = g (encode x))
    (round_trip : ∀ x, P x → decode (encode x) = x)
    (n : Nat) (x : α) (hx : P x) :
    decode (iter g n (encode x)) = iter f n x := by
  rw [← map_iter_on f g encode P closed step_ok n x hx]
  exact round_trip _ (iter_preserves f P closed n x hx)

theorem observe_iter_on {α : Type u} {β : Type v} {γ : Type w}
    (f : α → α) (g : β → β) (encode : α → β)
    (observe : α → γ) (readout : β → γ)
    (P : α → Prop) (closed : ∀ x, P x → P (f x))
    (step_ok : ∀ x, P x → encode (f x) = g (encode x))
    (readout_ok : ∀ x, P x → readout (encode x) = observe x)
    (n : Nat) (x : α) (hx : P x) :
    readout (iter g n (encode x)) = observe (iter f n x) := by
  rw [← map_iter_on f g encode P closed step_ok n x hx]
  exact readout_ok _ (iter_preserves f P closed n x hx)

theorem decoded_state_forces_injective {α : Type u} {β : Type v}
    (encode : α → β) (decode : β → α) (P : α → Prop)
    (round_trip : ∀ x, P x → decode (encode x) = x)
    (x y : α) (hx : P x) (hy : P y) (h : encode x = encode y) : x = y := by
  calc
    x = decode (encode x) := (round_trip x hx).symm
    _ = decode (encode y) := congrArg decode h
    _ = y := round_trip y hy

end R110Compression

#print axioms R110Compression.iter_preserves
#print axioms R110Compression.map_iter_on
#print axioms R110Compression.decode_iter_on
#print axioms R110Compression.observe_iter_on
#print axioms R110Compression.decoded_state_forces_injective
