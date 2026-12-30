/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedAngularFactorExact

/-! # The singular inverse-cube multiplier as a finite positive reference measure -/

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


def weight (D : Matched.Seed) (y : Space) :=
  D.packet.f y * ⟪Layer.axis 0,y⟫^2 / ‖y‖^3

theorem weight_nonneg (D : Matched.Seed) (y : Space) : 0 ≤ weight D y :=
  div_nonneg (mul_nonneg (D.packet.p y) (sq_nonneg _)) (by positivity)

theorem weight_meas (D : Matched.Seed) : Measurable (weight D) := by
  have c := D.packet.c
  unfold weight
  fun_prop

theorem weight_int (D : Matched.Seed) : Integrable (weight D) := by
  obtain ⟨R,b⟩ := D.packet.k.isCompact.isBounded.subset_closedBall (0:Space)
  obtain ⟨C,c⟩ := D.packet.k.exists_bound_of_continuous D.packet.c
  have u : Integrable (RelBackground.part (|R|+1)) :=
    Measure.ae_count_iff.mp (integrable_inverse R).prod_right_ae 0
  refine (u.const_mul (|R| * C)).mono' (weight_meas D).aestronglyMeasurable ?_
  filter_upwards with y
  have p : 0 ≤ C := (norm_nonneg _).trans (c y)
  by_cases n : D.packet.f y = 0
  · simp only [weight,n,zero_mul,zero_div,norm_zero,RelBackground.part]
    rw [Set.indicator_apply]
    split_ifs <;> positivity
  have g := mem_closedBall_zero_iff.mp (b (subset_tsupport _ n))
  have i : y ∈ ball (0:Space) (4*(|R|+1)) :=
    mem_ball_zero_iff.mpr (by linarith [abs_nonneg R,le_abs_self R])
  have h : ‖radialTest D 0 1 (Layer.axis 0) y‖ ≤ C * (‖y‖^2)⁻¹ :=
    radial_bound (by simpa [Real.norm_eq_abs] using c y)
  have e : weight D y = ‖y‖ * radialTest D 0 1 (Layer.axis 0) y := by
    by_cases a : y = 0
    · simp [a,weight]
    simp only [weight,radialTest,Collision.H,zero_pow,ne_eq,OfNat.ofNat_ne_zero,
      not_false_eq_true,zero_add,Real.sqrt_sq (norm_nonneg _),inv_one,one_smul]
    field_simp
  rw [e,norm_mul,norm_norm,RelBackground.part,indicator_of_mem i,mul_assoc]
  exact mul_le_mul (g.trans (le_abs_self R)) h (norm_nonneg _) (abs_nonneg _)

def moment (D : Matched.Seed) (l : ℝ) :=
  ∫ y, weight D y * reciprocal D.mass l y

theorem moment_smooth (D : Matched.Seed) : ContDiff ℝ ∞ (moment D) := by
  let μ := volume.withDensity fun y => ENNReal.ofReal (weight D y)
  have f : IsFiniteMeasure μ := by
    constructor
    unfold μ
    rw [withDensity_apply _ MeasurableSet.univ,Measure.restrict_univ,
      ← ofReal_integral_eq_lintegral_ofReal (weight_int D) (Eventually.of_forall (weight_nonneg D))]
    exact ENNReal.ofReal_lt_top
  have k : ∀ᵐ y ∂μ, y ∈ tsupport D.packet.f := by
    apply (ae_withDensity_iff (weight_meas D).ennreal_ofReal).mpr
    filter_upwards with y h
    apply subset_tsupport
    intro e
    exact h (by simp [weight,e])
  have g := ContDiff.parametric_integral (μ:=μ) (f:=reciprocal D.mass) D.packet.k subset_rfl
    (measure_ne_top _ _) D.smooth_reciprocal
  rw [Measure.restrict_eq_self_of_ae_mem k] at g
  have e (l : ℝ) : moment D l = ∫ y, reciprocal D.mass l y ∂μ := by
    rw [moment,integral_withDensity_eq_integral_toReal_smul (weight_meas D).ennreal_ofReal
      (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
    simp only [ENNReal.toReal_ofReal (weight_nonneg D _),smul_eq_mul]
  exact (funext e).symm ▸ g

end Reciprocal

end Onset
end Resolved

end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
