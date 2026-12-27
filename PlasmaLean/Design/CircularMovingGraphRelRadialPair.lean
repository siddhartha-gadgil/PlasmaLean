/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphRelRadialTotal

/-! # Physical pressure jump for the two reacting regions -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel

open MeasureTheory Set PlasmaLean.Contract
open scoped NNReal

open Fields Real
open scoped RealInnerProductSpace

namespace Kernel

open PlasmaLean.Circular.Construction.Flow.Persist.Burn

/-- On the same two regions as the original gain and ledger statements,
all charge and current moments vanish. At every pulse time the physical
pressure jump is the scalar jump times the Euclidean metric. -/
theorem paired_tensors :
    ∃ a : Preparation, ∀ c ∈ Icc (52000:ℝ) 52002,
    ∃ x : Zone a c 1, ∃ y : Zone a c 0.9,
      x.Performance ∧ y.Performance ∧
      ∀ t, ∀ h : t ∈ Icc (0:ℝ) 10, x.netCharge h = 0 ∧ y.netCharge h = 0 ∧
        x.netCurrent h = 0 ∧ y.netCurrent h = 0 ∧
        ∀ r s : Space, x.pascalTensor h r s = 512696.52288*⟪r,s⟫ ∧
          y.pascalTensor h r s = 461426.870592*⟪r,s⟫ ∧
          x.pascalTensor h r s - y.pascalTensor h r s = 51269.652288*⟪r,s⟫ := by
  obtain ⟨a,f⟩ := paired
  refine ⟨a,fun c hc => ?_⟩
  obtain ⟨x,y,p,q,k⟩ := f c hc
  refine ⟨x,y,p,q,fun t h => ⟨x.charge_zero h,y.charge_zero h,x.current_zero h,
    y.current_zero h,fun r s => ?_⟩⟩
  obtain ⟨u,v,w⟩ := k t h
  rw [x.pascal_tensor h,y.pascal_tensor h,← sub_mul,w,u,v]
  exact ⟨rfl,rfl,rfl⟩

end Kernel

end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel
