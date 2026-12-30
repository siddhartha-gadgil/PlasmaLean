/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedAngularInertia

/-! # Rescaling the scattering moment and proving strict positivity through the cold limit -/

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
open Mollifier Mollifier.Residual

variable {τ β c ε T M K₀ w Λ L F : ℝ} {v : Device τ β}
    {x : Zone v.a c 1} {e : ℝ} {rate : Fin 6 → ℝ → ℝ}
    {S : ℝ → Ray.MatrixField} {u : Traces v} {J : Gaps u}
    {W : Set Space} {hi : Rel.Collision.A+7000 ≤ F}


open Pulse MaxwellGroup RelJump
open Pulse.Spatial Cuts
variable {α : Fin 6 → ℝ} {b : Family J x (chargeUnit ε) M 10}


variable {d : BalancedPulse b W S w Λ L F hi rate} {C₀ K : ℝ} {D : Set Space}
  {y : Zone v.a c 0.9} {z : ℝ → Space → Cell}
open WaveZone MaxwellGroup.Kirchhoff Discrepancy.Exterior

variable {A B V : MaxwellGroup.State} {I : ℝ → MaxwellGroup.State} {s t δ : ℝ}

namespace Onset
open Angular

variable {dc : BalancedPulse b W S w Λ L F hi (fun i z => α i/z^3)}

variable {D : Matched.Seed} {j y : Space} {m l a : ℝ}

namespace Reciprocal


theorem moment_pos (D : Matched.Seed) (g : Invariant D.packet.f) (l : ℝ) :
    0 < moment D l := by
  let f := fun y : Space => D.packet.f y * ⟪Layer.axis 0,y⟫^2
  let H := fun y : Space => Layer.reciprocal D.mass l y * weight D y
  have a : Integrable H := by
    apply (weight_int D).bdd_mul (c:=D.mass⁻¹)
    · unfold Layer.reciprocal Collision.H
      exact Measurable.aestronglyMeasurable (by fun_prop)
    filter_upwards with y
    have p := D.mass_pos
    have t : D.mass ≤ Collision.H D.mass (l • y) :=
      (Real.le_sqrt p.le (by positivity)).mpr (le_add_of_nonneg_right (sq_nonneg _))
    rw [Layer.reciprocal,Real.norm_of_nonneg (inv_nonneg.mpr (p.le.trans t))]
    simpa only [one_div] using one_div_le_one_div_of_le p t
  have h : 0 ≤ᵐ[volume] H := by
    filter_upwards with y
    exact mul_nonneg (inv_nonneg.mpr (Collision.H_pos D.mass_pos _).le) (weight_nonneg D _)
  rw [moment,show (fun y => weight D y * Layer.reciprocal D.mass l y) = H from funext fun _ => mul_comm _ _]
  refine lt_of_le_of_ne (integral_nonneg_of_ae h) ?_
  intro e
  have z := (integral_eq_zero_iff_of_nonneg_ae h a).mp e.symm
  have q : f =ᵐ[volume] 0 := by
    filter_upwards [z] with y k
    by_cases i : y = 0
    · simp [f,i]
    have p := (inv_pos.mpr (Collision.H_pos D.mass_pos (l • y))).ne'
    exact (div_eq_zero_iff.mp ((mul_eq_zero.mp k).resolve_left p)).resolve_right
      (pow_ne_zero _ (norm_ne_zero_iff.mpr i))
  have c : Continuous f := D.packet.c.mul ((continuous_const.inner continuous_id).pow 2)
  have u : Layer.axis 0 ≠ 0 := norm_pos_iff.mp (by rw [Layer.unit_axis]; norm_num)
  obtain ⟨y,t⟩ := hits_axis g one_pos u
  simp only [inv_one,one_smul] at t
  exact t (congrFun (Measure.eq_of_ae_eq q c continuous_zero) y)

theorem radial_scale (D : Matched.Seed) (p : 0 < l) :
    radialMultiplier D D.mass l = l^2 * moment D l := by
  let g := fun y => weight D y * Layer.reciprocal D.mass l y
  have e := Measure.integral_comp_inv_smul_of_nonneg (volume : Measure Space) g p.le
  simp only [smul_eq_mul,show Module.finrank ℝ Space = 3 from finrank_euclideanSpace_fin] at e
  have q (y) : radialTest D D.mass l (Layer.axis 0) y = l⁻¹ * g (l⁻¹ • y) := by
    simp only [radialTest,g,weight,Layer.reciprocal,real_inner_smul_right,norm_smul,
      Real.norm_of_nonneg (inv_pos.mpr p).le,smul_inv_smul₀ p.ne']
    by_cases z : y = 0
    · simp [z]
    have u := Collision.H_pos D.mass_pos y
    field_simp
  rw [radialMultiplier,funext q,integral_const_mul,e]
  change _ = l^2 * (∫ y, g y)
  field_simp

end Reciprocal

end Onset
end Resolved

end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
