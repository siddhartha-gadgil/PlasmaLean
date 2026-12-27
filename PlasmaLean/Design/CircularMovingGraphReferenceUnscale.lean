/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphReferenceStack

/-! # Exterior data in normalized units -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow
open Set Filter Topology Fields MeasureTheory Real
open scoped Interval
open PolynomialField Vacuum Design.RationalStellarator Real Rotation
open Harmonic Axis Control Forms Contract CircleEquation
open PlasmaLean.Circular.CoilControl.Newton

open PhaseData Stress Metric Persist

open CoilControl
open scoped Classical

namespace Persist.GraphMetric

namespace ReferenceStack

variable {i o : CurvedFace} {l μ p q : ℝ} {U V D : Set Space}
    (r : ReferenceStack i o l μ p q U V D)

include r

theorem unscaled_vac (pl : 0 < l) : VacuumField D o.Y := by
  have v := r.vo.smul l⁻¹
  rwa [inv_smul_smul₀ pl.ne'] at v

theorem unscaled_period (pl : 0 < l) : poloidalPeriod o.Y o.R o.z 0 = 0 := by
  have h := r.zero
  simp only [poloidalPeriod,torusForm,Pi.smul_apply,ContinuousLinearMap.comp_apply,
    innerSL_apply_apply,real_inner_smul_left,intervalIntegral.integral_const_mul] at h ⊢
  exact (mul_eq_zero.mp h).resolve_left pl.ne'

end ReferenceStack
end Persist.GraphMetric
end PlasmaLean.Circular.Construction.Flow
