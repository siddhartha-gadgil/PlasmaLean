/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedWallPhysicalFastReactionLimit

/-! # Strong evolution equation for the isotropized kinetic limit -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
open Fields MeasureTheory Set Filter Topology Metric
open Bath.Burn Bath.Burn.Rel
open scoped NNReal ENNReal ContDiff RealInnerProductSpace

open Layer
namespace Matched
open PhaseData CoilControl CoilControl.SmoothBoundary CurvedFace Dilute.FirstFlux
open Fields.QSRank Vacuum RelBackground
open scoped Classical

namespace Resolved
open Kernel Flight Flight.Species Rel.Mild MaxwellGroup
open Rel.Kernel.Local.Reaction (Parameters Activation)
open Rel.Transfer (Sensors)
open Rel.Transfer.Sensors (shift)
open scoped Interval
open Pulse SheetRun Column
open Pulse.Discrepancy Pulse.Discrepancy.Exterior Pulse.Discrepancy.Comparison
open Pulse.Exterior Mollifier
open Forms Contract
open Mild.Pulse.Spatial Cuts Bath.Burn.Retain
open Burn.Operating hiding I Layer SpatialLedger SpatialErrors
open Gross.Tree.Kinetic Gross.Tree.Kinetic.Joint
open Rel.Kernel.Local.Reaction Rel.Transfer RelJump
open MeteredRun Conduction Planar.Kinetic

namespace WallPhysical
open Occupation.Variable Orbit

variable {τ β c ε M w Λ L F : ℝ} {v : Device τ β}
    {x : Zone v.a c 1} {y : Zone v.a c 0.9} {rate : Fin 6 → ℝ → ℝ}
    {S : ℝ → Ray.MatrixField} {u : Traces v} {J : Gaps u}
    {W : Set Space} {hi : Rel.Collision.A+7000 ≤ F}
    {b : Family J x (Spatial.chargeUnit ε) M 10}
variable {α : Fin 6 → ℝ}

namespace Fast
open Angular
variable {d : Loaded b W S w Λ} {η ρ s : ℝ} {χ ψ : Weight} {Y : ℝ → RelJump.Square}

/-- The relaxed path is strongly differentiable in the entire phase
Hilbert space and the derivative at each interior time is the physical
local collision operator. -/
theorem Chamber.ode (h : Chamber d L hi) (y : Isotropic d L hi Y)
    (a : TrialSource b hi) :
    ∃ V : ℝ → RelJump.Square, ContinuousOn V (Ioo (0:ℝ) 10) ∧
    ∀ t ∈ Ioo (0:ℝ) 10, HasDerivAt Y (V t) t ∧
      ∃ X : Total, ⇑X =ᵐ[Species.ν] ⇑(Y t) ∧ Truncated L X ∧
        ⇑(V t) =ᵐ[Species.ν] collision a t X := by
  let z (n : ℕ) := 1 / ((n:ℝ)+1)
  have q (n : ℕ) : 0 < z n := by unfold z; positivity
  have l : Tendsto z atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  choose χ u r using fun n => y.approximate (z n) (q n)
  obtain ⟨K,p,k⟩ := costAt b L hi
  obtain ⟨V,j⟩ := h.velocity y a
  let f := fun n => curve (u n).trial.test
  let g := fun n => curve (u n).trial.slope_test
  have d : TendstoUniformlyOn g V atTop (Ioo (0:ℝ) 10) := by
    have m := (l.const_mul K).add l
    rw [mul_zero,add_zero] at m
    refine Metric.tendstoUniformlyOn_iff.mpr fun η w => ?_
    filter_upwards [m.eventually (gt_mem_nhds w)] with n b t ht
    obtain ⟨X,i,s₁,o⟩ := j t ht
    have e := (r n t (Ioo_subset_Icc_self ht)).congr (i.symm.sub EventuallyEq.rfl)
    have x := (u n).velocity p k a _ ht ((Lp.memLp _).ae_eq i.symm) s₁ e
    exact (dist_of_bound o (curve_ae (u n).trial.slope_test t) x).trans_lt b
  have m (t : ℝ) (ht : t ∈ Ioo (0:ℝ) 10) : Tendsto (fun n => f n t) atTop (𝓝 (Y t)) := by
    refine Metric.tendsto_nhds.mpr fun η w => ?_
    filter_upwards [l.eventually (gt_mem_nhds w)] with n b
    rw [dist_comm]
    exact (dist_of_bound (u:=Y t) (EventuallyEq.refl _ _) (curve_ae (u n).trial.test t)
      (r n t (Ioo_subset_Icc_self ht))).trans_lt b
  refine ⟨V,d.continuousOn (Eventually.of_forall fun n =>
    (curve_cont (u n).trial.slope_test).continuousOn).frequently,fun t ht => ⟨?_,j t ht⟩⟩
  exact hasDerivAt_of_tendstoUniformlyOn isOpen_Ioo d
    (Eventually.of_forall fun n s _ => (u n).trial.curve_deriv s) m ht

end Fast

end WallPhysical
end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
