/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphBurnBoschSegment
public meta import Lean.Elab.Tactic.Basic
public meta import PlasmaLean.Design.CircularMovingGraphBurnBoschSegment

/-! # Builder for checked panels

Integer division and square roots here only select proposed endpoints. The
resulting proof contains one application of `Segment.single` per panel and
one application of `Segment.join` at each split. The kernel checks the
integer comparisons in every leaf. No list recursion occurs in a leaf.
-/

@[expose] public section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Bosch
namespace Builder
open Lean Meta Elab Tactic

meta def digitFloor (r : Ratio) : Nat := Nat.sqrt (r.n * 10^20 / r.d)

meta def propose (i : Nat) : Box :=
  let a := Nat.sqrt (16 * 34382700^2 / (i+1))
  let b := Nat.sqrt (16 * 34382700^2 / i) + 1
  let l := if 144 ≤ i ∧ i < 1296 then digitFloor (kernelLo i b) else 0
  ⟨a,b,l,digitFloor (kernelHi i a)+1,digitFloor (weightLo i),digitFloor (weightHi i)+1⟩

meta def point (p : Box) : Expr :=
  mkAppN (mkConst ``Box.mk) (#[p.a,p.b,p.l,p.u,p.w,p.z].map mkRawNatLit)

meta def sums (s : Totals) : Expr :=
  mkAppN (mkConst ``Totals.mk) (#[s.low,s.high,s.sq,s.fuel,s.above,s.below].map mkRawNatLit)

meta def same (s : Totals) : Expr :=
  mkApp2 (mkConst ``Eq.refl [Level.one]) (mkConst ``Totals) (sums s)

meta def leaf (i : Nat) : Totals × Expr :=
  let p := propose i
  let t := packet i p
  let yes := mkApp2 (mkConst ``Eq.refl [Level.one]) (mkConst ``Bool) (mkConst ``Bool.true)
  (t, mkAppN (mkConst ``Segment.single) #[mkRawNatLit i,point p,sums t,yes,same t])

meta def assemble (i j : Nat) : Nat → Totals × Expr
  | 0 => leaf i
  | d+1 =>
    if j ≤ i+1 then leaf i else
    let k := (i+j)/2
    let (l,x) := assemble i k d
    let (r,y) := assemble k j d
    let t := combine l r
    (t,mkAppN (mkConst ``Segment.join) #[mkRawNatLit i,mkRawNatLit k,mkRawNatLit j,
      sums l,sums r,sums t,x,y,same t])

syntax (name := burnCert) "burn_cert" num num : tactic

@[tactic burnCert] meta def evalBurnCert : Tactic := fun stx => do
  let i := stx[1].isNatLit?.getD 0
  let j := stx[2].isNatLit?.getD 0
  unless i < j do throwError "empty panel segment"
  let g ← getMainGoal
  let ty ← instantiateMVars (← g.getType)
  let (_,proof) := assemble i j ((j-i).log2+1)
  g.assign (← mkExpectedTypeHint proof ty)
  replaceMainGoal []

end Builder

end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Bosch
