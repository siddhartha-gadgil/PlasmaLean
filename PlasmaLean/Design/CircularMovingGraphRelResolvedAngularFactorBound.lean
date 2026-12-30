/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedAngularFactor

/-! # Local integrable majorant for the radial drag multiplier -/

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



theorem radial_bound {C : ℝ} (i : |D.packet.f (l⁻¹ • y)| ≤ C) :
    ‖radialTest D m l (Layer.axis 0) y‖ ≤ C * (‖y‖^2)⁻¹ := by
  by_cases k : y = 0
  · simp [k,radialTest]
  have p := norm_pos_iff.mpr k
  have h : ‖y‖ ≤ Collision.H m y :=
    (Real.le_sqrt p.le (by positivity)).mpr (le_add_of_nonneg_left (sq_nonneg _))
  have t := lt_of_lt_of_le p h
  have d : |⟪Layer.axis 0,y⟫| ≤ ‖y‖ := by
    simpa only [Layer.unit_axis,one_mul] using abs_real_inner_le_norm (Layer.axis 0) y
  have u : ⟪Layer.axis 0,y⟫^2 ≤ ‖y‖^2 := by
    simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) d 2
  rw [radialTest,Real.norm_eq_abs,abs_div,abs_mul,abs_of_nonneg (sq_nonneg ⟪Layer.axis 0,y⟫),
    abs_of_pos (by positivity : 0 < ‖y‖^3 * Collision.H m y)]
  rw [div_le_iff₀ (by positivity)]
  have q := (abs_nonneg _).trans i
  refine (mul_le_mul i u (sq_nonneg _) q).trans ?_
  calc C * ‖y‖ ^ 2 = C * (‖y‖ ^ 2)⁻¹ * (‖y‖ ^ 3 * ‖y‖) := by field_simp
       _ ≤ _ := mul_le_mul_of_nonneg_left
         (mul_le_mul_of_nonneg_left h (by positivity)) (by positivity)


theorem radial_multiplier_cont (D : Matched.Seed) (m : ℝ) :
    ContinuousOn (radialMultiplier D m) (Ioc (0:ℝ) 1) := by
  obtain ⟨R,b⟩ := D.packet.k.isCompact.isBounded.subset_closedBall (0:Space)
  obtain ⟨C,c⟩ := D.packet.k.exists_bound_of_continuous D.packet.c
  have u : Integrable (RelBackground.part (|R|+1)) :=
    Measure.ae_count_iff.mp (integrable_inverse R).prod_right_ae 0
  refine continuousOn_of_dominated (F:=fun l => radialTest D m l (Layer.axis 0)) ?_ ?_
    (u.const_mul C) ?_
  · intro l _
    have a := D.packet.c
    unfold radialTest Collision.H
    apply Measurable.aestronglyMeasurable
    fun_prop
  · intro l h
    filter_upwards with y
    rw [RelBackground.part]
    by_cases i : y ∈ ball (0:Space) (4 * (|R|+1))
    · rw [indicator_of_mem i]
      exact radial_bound (by simpa [Real.norm_eq_abs] using c (l⁻¹ • y))
    have g : D.packet.f (l⁻¹ • y) = 0 := by
      by_contra k
      have a := mem_closedBall_zero_iff.mp (b (subset_tsupport _ k))
      have e := mul_le_of_le_one_left (norm_nonneg (l⁻¹ • y)) h.2
      nth_rw 1 [← Real.norm_of_nonneg h.1.le] at e
      rw [← norm_smul,smul_inv_smul₀ h.1.ne'] at e
      exact i (mem_ball_zero_iff.mpr (by linarith [le_abs_self R,abs_nonneg R]))
    simp [indicator_of_notMem i,radialTest,g]
  filter_upwards with y
  intro l h
  have a := D.packet.c
  have hl := h.1.ne'
  unfold radialTest
  apply ContinuousAt.continuousWithinAt
  fun_prop

end Onset
end Resolved

end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
