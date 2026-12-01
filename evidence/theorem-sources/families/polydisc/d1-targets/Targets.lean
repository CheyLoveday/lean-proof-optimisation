import FusedDefs
import Lean

set_option maxRecDepth 4000000
set_option maxHeartbeats 0

open Lean Meta Elab in
run_meta do
  let n := 19337098
  let p := Lean.mkApp (Lean.mkConst ``polyOf) (Lean.mkNatLit n)
  let d := Lean.mkApp (Lean.mkConst ``derivHL) p
  let result := Lean.mkApp2 (Lean.mkConst ``normalResultant) p d
  let lhs := Lean.mkApp2 (Lean.mkConst ``Option.isSome [.zero]) (Lean.mkConst ``Int) result
  let rhs := Lean.mkConst ``true
  let ty ← Lean.Meta.mkEq lhs rhs
  let pf ← Lean.Meta.mkEqRefl rhs
  Lean.addDecl (.thmDecl {
    name := `TargetA.check,
    levelParams := [],
    type := ty,
    value := pf })

open Lean Meta Elab in
run_meta do
  let n := 19337098
  let p := Lean.mkApp (Lean.mkConst ``polyOf) (Lean.mkNatLit n)
  let d := Lean.mkApp (Lean.mkConst ``derivHL) p
  let result := Lean.mkApp2 (Lean.mkConst ``PolyFused.normalResultantTrimmed) p d
  let lhs := Lean.mkApp2 (Lean.mkConst ``Option.isSome [.zero]) (Lean.mkConst ``Int) result
  let rhs := Lean.mkConst ``true
  let ty ← Lean.Meta.mkEq lhs rhs
  let pf ← Lean.Meta.mkEqRefl rhs
  Lean.addDecl (.thmDecl {
    name := `TargetB.check,
    levelParams := [],
    type := ty,
    value := pf })

#print axioms TargetA.check
#print axioms TargetB.check
