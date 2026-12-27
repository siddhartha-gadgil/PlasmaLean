/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphRelKernelSegment
public meta import Lean.Elab.Tactic.Basic
public meta import PlasmaLean.Design.CircularMovingGraphBurnBoschBuilder
public meta import PlasmaLean.Design.CircularMovingGraphRelKernelSegment

/-! # Compact proof builder for the relativistic comparison grid -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel

open MeasureTheory Set PlasmaLean.Contract
open scoped NNReal

open Fields Real
open scoped RealInnerProductSpace

namespace Kernel

namespace Builder

open Lean Meta Elab Tactic
open Bosch (Box Totals combine)
open Bosch.Builder (digitFloor sums same)

/-- Propose six integers for one row. Each resulting comparison is still checked
by conversion in the proof of the corresponding singleton segment. -/
meta def propose (i : Nat) : Box :=
  let a := Nat.sqrt (scale * 34382700^2 / hi i)
  let b := Nat.sqrt (scale * 34382700^2 / lo i) + 1
  let l := if plateau i then digitFloor (kernelLo i b) else 0
  let u := if miss i then 0 else digitFloor (kernelHi i a)+1
  ⟨a,b,l,u,digitFloor (weightLo i),digitFloor (weightHi i)+1⟩

/-- A checked leaf uses reflexivity on the integer test and on the packet total. -/
meta def leaf (i : Nat) : Totals × Expr :=
  let p := propose i
  let t := packet i p
  let yes := mkApp2 (mkConst ``Eq.refl [Level.one]) (mkConst ``Bool) (mkConst ``Bool.true)
  (t, mkAppN (mkConst ``Segment.single) #[mkRawNatLit i,Bosch.Builder.point p,sums t,yes,same t])

/-- A balanced tree avoids evaluating a recursive computation over the full grid
in any individual integer equality. -/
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

syntax (name := relKernelCert) "rel_kernel_cert" num num : tactic

/-- Produce a proof of a specified segment total. A wrong total fails type checking. -/
@[tactic relKernelCert] meta def evalRelKernelCert : Tactic := fun stx => do
  let i := stx[1].isNatLit?.getD 0
  let j := stx[2].isNatLit?.getD 0
  unless i < j do throwError "empty panel segment"
  let g ← getMainGoal
  let ty ← instantiateMVars (← g.getType)
  let (_,proof) := assemble i j ((j-i).log2+1)
  g.assign (← mkExpectedTypeHint proof ty)
  replaceMainGoal []

end Builder

end Kernel

end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel
