/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphRelResolvedWallPhysicalFastFreezePanelData
public meta import Lean.Elab.Tactic.Basic
public meta import PlasmaLean.Design.CircularMovingGraphBurnBoschBuilder
public meta import PlasmaLean.Design.CircularMovingGraphRelResolvedWallPhysicalFastFreezePanelData

/-! # Balanced proof construction for the two kinetic majorants -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric.Matched.Resolved.WallPhysical.Fast.Charged.Panel
open PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn
open Rel.Kernel

open Lean Meta Elab Tactic

/-- Propose a rounded panel upper endpoint. The kernel checks every integer
comparison by reduction when the singleton certificate is applied. -/
meta def leaf (i : Nat) : Expr :=
  let a := Nat.sqrt (scale * 34382700^2 / hi i)
  let b := Nat.sqrt (scale * 34382700^2 / lo i) + 1
  let u := if miss i then 0 else Bosch.Builder.digitFloor (kernelHi i a)+1
  let p : Bosch.Box := ⟨a,b,0,u,0,0⟩
  let yes := mkApp2 (mkConst ``Eq.refl [Level.one]) (mkConst ``Bool) (mkConst ``Bool.true)
  mkAppN (mkConst ``Cover.one) #[mkRawNatLit i,Bosch.Builder.point p,yes]

meta def assemble (i j : Nat) : Nat → Expr
  | 0 => leaf i
  | d+1 =>
    if j ≤ i+1 then leaf i else
    let k := (i+j)/2
    mkAppN (mkConst ``Cover.join) #[mkRawNatLit i,mkRawNatLit k,mkRawNatLit j,
      assemble i k d,assemble k j d]

syntax (name := chargedPanelCert) "charged_panel_cert" num num : tactic

@[tactic chargedPanelCert] meta def evalChargedPanelCert : Tactic := fun stx => do
  let i := stx[1].isNatLit?.getD 0
  let j := stx[2].isNatLit?.getD 0
  unless i < j do throwError "empty panel interval"
  let g ← getMainGoal
  let ty ← instantiateMVars (← g.getType)
  let proof := assemble i j ((j-i).log2+1)
  g.assign (← mkExpectedTypeHint proof ty)
  replaceMainGoal []

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric.Matched.Resolved.WallPhysical.Fast.Charged.Panel
