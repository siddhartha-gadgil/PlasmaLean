/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelColumnAdjointFieldLaw

/-! # One-point Kato probes and radial weights on a capped phase space -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Column.Change
open Fields MeasureTheory Set Filter Topology Real Metric Planar
open scoped RealInnerProductSpace ContDiff NNReal Convolution
open Rel.Kernel

namespace Front
open Flight Flight.Species

abbrev Phase := (ℝ × ℝ) × Space

/-- The open momentum ball is chosen larger than the support of both densities. -/
def region (T R : ℝ) := (Planar.slab T).prod (volume.restrict (ball (0:Space) R))

def velocity (i : Fin 6) (p : Space) := Kinetic.velocity (i,p) 2

def integrand (i : Fin 6) (G : Phase → Space) (D : Phase → ℝ)
    (φ : ℝ × ℝ → ℝ) (ρ : Space → ℝ) (y : Phase) :=
  -(D y * (fderiv ℝ φ y.1 (1,velocity i y.2) * ρ y.2 +
    φ y.1 * fderiv ℝ ρ y.2 (G y)))

/-- Kato after discarding the nonnegative terminal pairing. A and M bound
the initial density difference and absolute residual on the capped region.
The compact normal support is required only on the time interval. -/
def Kato (T R A M : ℝ) (i : Fin 6) (G : Phase → Space) (D : Phase → ℝ) : Prop :=
  ∀ φ : ℝ × ℝ → ℝ, ContDiff ℝ ∞ φ → (∀ x, 0 ≤ φ x) →
    (∃ W : ℝ, ∀ t ∈ Icc 0 T, ∀ z, W < |z| → φ (t,z) = 0) →
    ∀ ρ : Space → ℝ, ContDiff ℝ ∞ ρ → (∀ p, 0 ≤ ρ p) →
    (∀ p q, ‖p‖ = ‖q‖ → ρ p = ρ q) →
    Integrable (integrand i G D φ ρ) (region T R) ∧
      (∫ y, integrand i G D φ ρ y ∂region T R) ≤
        (A * (∫ z : ℝ, φ (0,z)) + M * ∫ x, φ x ∂Planar.slab T) *
          ∫ p in ball (0:Space) R, ρ p

/-- The only momentum weight estimates needed for the strip argument. -/
structure Weight (R ε U : ℝ) (ρ : Space → ℝ) : Prop where
  smooth : ContDiff ℝ ∞ ρ
  pos : ∀ p, 0 ≤ ρ p
  radial : ∀ p q, ‖p‖ = ‖q‖ → ρ p = ρ q
  mass : (∫ p in ball (0:Space) R, ρ p) ≤ U
  slope : ∀ p V : Space, |fderiv ℝ ρ p V| ≤ 2 * ‖V‖ / ε * ρ p

theorem unit_weight (R : ℝ) :
    Weight R 1 (volume.real (ball (0:Space) R)) (fun _ => 1) where
  smooth := contDiff_const
  pos := fun _ => zero_le_one
  radial := fun _ _ _ => rfl
  mass := by simp
  slope := by intro p V; simp

theorem inverse_weight {R ε : ℝ} (p : 0 ≤ R) (e : 0 < ε) :
    Weight R ε (surface * R) (fun x => w ε ‖x‖) where
  smooth := (contDiff_const.add (contDiff_id.norm_sq ℝ)).inv (fun x => by
    change ε^2 + ‖x‖^2 ≠ 0
    positivity)
  pos := fun x => Compensated.wp ε ‖x‖
  radial := fun x y h => by rw [h]
  mass := weight_mass e p
  slope := by
    intro x V
    let f (y : Space) := w ε ‖y‖
    have df : ContDiff ℝ ∞ f :=
      (contDiff_const.add (contDiff_id.norm_sq ℝ)).inv (fun y => by
        change ε^2 + ‖y‖^2 ≠ 0
        positivity)
    let z (t : ℝ) := x+t • V
    have zp : z 0 = x := by simp [z]
    have dz : HasDerivAt z V 0 := by
      simpa [z] using (((hasDerivAt_id' (0:ℝ)).smul_const V).const_add x)
    have d := ((df.differentiable (by simp) (z 0)).hasFDerivAt.comp_hasDerivAt 0 dz).unique
      ((dz.norm_sq.const_add (ε^2)).inv (by simp [zp]; positivity))
    rw [zp] at d
    change |fderiv ℝ f x V| ≤ _
    simp only [d,abs_div,abs_neg,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2),abs_pow,abs_of_pos (show 0 < ε^2 + ‖x‖^2 by positivity)]
    unfold w Compensated.w
    field_simp
    nlinarith [mul_le_mul_of_nonneg_right (abs_real_inner_le_norm x V) e.le,
      mul_le_mul_of_nonneg_right (sq_nonneg (ε - ‖x‖)) (norm_nonneg V),
      mul_nonneg (sq_nonneg ε) (norm_nonneg V),mul_nonneg (sq_nonneg ‖x‖) (norm_nonneg V)]

/-- Compactness is used only for a strictly subluminal speed bound. -/
theorem gap (i : Fin 6) (R : ℝ) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ p ∈ ball (0:Space) R, |velocity i p| ≤ 1-δ := by
  have k := isCompact_closedBall (0:Space) (max R 0)
  obtain ⟨p,_,m⟩ := k.exists_isMaxOn (nonempty_closedBall.mpr (le_max_right _ _))
    (Average.continuous_V (masses_pos i)).norm.continuousOn
  have h : ‖Average.V (masses i) p‖ < 1 := by
    have a := masses_pos i
    have b : ‖p‖ < Collision.H (masses i) p := by
      unfold Collision.H
      exact Real.lt_sqrt_of_sq_lt (by nlinarith)
    rw [Average.V,norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr ((norm_nonneg _).trans_lt b)),
      inv_mul_lt_iff₀ ((norm_nonneg _).trans_lt b),mul_one]
    exact b
  refine ⟨_,sub_pos.mpr h,fun x hx => ?_⟩
  rw [sub_sub_cancel,← Real.norm_eq_abs]
  exact (PiLp.norm_apply_le _ _).trans
    (m (ball_subset_closedBall (ball_subset_ball (le_max_left _ _) hx)))

end Front
end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Column.Change
