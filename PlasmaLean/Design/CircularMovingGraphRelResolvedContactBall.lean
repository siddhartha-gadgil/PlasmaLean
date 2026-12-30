/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedContactTorus

/-! # A contact with a round sphere has tangential velocity -/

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

open Mild.Pulse.Spatial Cuts Bath.Burn.Retain
open Burn.Operating hiding I Layer SpatialLedger SpatialErrors
open Gross.Tree.Kinetic
open MeasureTheory.Measure
namespace Grazing
variable {W D A : Set Space} {y : SI.System W} {i : Fin 4} {z : Book} {P : Measure Book}
    {T : Set ℝ} {δ a b t : ℝ}

variable {f g : ℝ → Space} {v : Space}

theorem round (U : Space) {ρ : ℝ} (p : 0 < ρ) : Along (ball U ρ) := by
  intro t f v h k a
  rw [frontier_ball _ p.ne',mem_sphere,dist_eq_norm] at k
  let d := fun s => ‖f s - U‖
  have q : 0 < d t := p.trans_eq k.symm
  have c : DifferentiableAt ℝ d t :=
    (h.sub_const U).differentiableAt.norm ℝ (norm_pos_iff.mp q)
  have z : IsLocalMax d t := by
    filter_upwards [a] with s i
    change ‖f s-U‖ ≤ ‖f t-U‖
    rw [k,← dist_eq_norm]
    exact mem_closedBall.mp (closure_ball_subset_closedBall i)
  have j := c.hasDerivAt
  rw [z.hasDerivAt_eq_zero j] at j
  have e := (hasDerivAt_const t ρ).div j q.ne'
  simp only [zero_mul,mul_zero,sub_zero,zero_div] at e
  have l := (e.smul (h.sub_const U)).add_const U
  have w : d t = ρ := k
  simp only [Pi.div_apply,w,div_self p.ne',one_smul,zero_smul,add_zero] at l
  refine ⟨_,?_,l,?_⟩
  · simp [w,p.ne']
  filter_upwards [c.continuousAt.eventually (lt_mem_nhds q)] with s (b : 0 < d s)
  rw [frontier_ball _ p.ne',mem_sphere,dist_eq_norm]
  change ‖(ρ / d s) • (f s-U) + U - U‖ = ρ
  rw [add_sub_cancel_right,norm_smul,Real.norm_of_nonneg (div_pos p b).le]
  exact div_mul_cancel₀ ρ b.ne'

end Grazing

end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
