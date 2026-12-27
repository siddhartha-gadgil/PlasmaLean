/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphLateralRadius

/-! # Lateral flux on a backward light cone -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Lateral
open Metric Fields MeasureTheory Set Filter Topology Real
open scoped RealInnerProductSpace ContDiff

abbrev cylinder (x : Space) (T : ℝ) :=
  (volume.restrict (closedBall x T)).prod (volume.restrict (Ioc (0:ℝ) T))

/-- The inequality tested by C¹ functions vanishing on the terminal slice
and off the spatial ball. Time zero enters through the initial term. -/
def Law (x : Space) (T : ℝ) (U : Space × ℝ → ℝ) (F : Space × ℝ → Space)
    (A : Space → ℝ) (G : Space × ℝ → ℝ) : Prop :=
  ∀ (φ a : Space × ℝ → ℝ) (b : Space × ℝ → Space →L[ℝ] ℝ),
    (∀ y s, HasDerivAt (fun t => φ (y,t)) (a (y,s)) s ∧
      HasFDerivAt (fun w => φ (w,s)) (b (y,s)) y) →
    Continuous a → Continuous b → (∀ y s, s ∈ Icc 0 T → 0 ≤ φ (y,s)) →
    (∀ y, φ (y,T) = 0) → (∀ y s, s ∈ Icc 0 T → T ≤ ‖y-x‖ → φ (y,s) = 0) →
    let g := fun p => -(U p * a p + b p (F p))
    Integrable g (cylinder x T) ∧
    (∫ p, g p ∂cylinder x T) ≤
      (∫ y in closedBall x T, A y * φ (y,0)) + ∫ p, G p * φ p ∂cylinder x T

structure Inputs (x : Space) (T v : ℝ) (U : Space × ℝ → ℝ) (F : Space × ℝ → Space)
    (A : Space → ℝ) (G : Space × ℝ → ℝ) : Prop where
  law : Law x T U F A G
  initial : IntegrableOn A (closedBall x T)
  error : Integrable G (cylinder x T)
  density : Measurable U
  mass : Integrable U (cylinder x T)
  pos : ∀ p, 0 ≤ U p
  speed : ∀ᵐ p ∂cylinder x T, ‖F p‖ ≤ v * U p

def budget (x : Space) (T : ℝ) (A : Space → ℝ) (G : Space × ℝ → ℝ) :=
  (∫ y in closedBall x T, |A y|) + ∫ p, |G p| ∂cylinder x T

variable {x : Space} {T v δ : ℝ} {U G : Space × ℝ → ℝ} {F : Space × ℝ → Space}
  {A : Space → ℝ} {ψ : ℝ → ℝ}

private theorem cost {α : Type} [MeasurableSpace α] {μ : Measure α}
    {a f : α → ℝ} {C : ℝ} (i : Integrable a μ) (bd : ∀ᵐ p ∂μ, f p ∈ Icc 0 C) :
    (∫ p, a p*f p ∂μ) ≤ (∫ p, |a p| ∂μ)*C := by
  by_cases j : Integrable (fun p => a p*f p) μ
  · rw [← integral_mul_const]
    apply integral_mono_ae j (i.abs.mul_const _)
    filter_upwards [bd] with p hp
    exact mul_le_mul (le_abs_self _) hp.2 hp.1 (abs_nonneg _)
  rw [integral_undef j,← integral_mul_const]
  exact integral_nonneg_of_ae (bd.mono fun p hp => mul_nonneg (abs_nonneg _) (hp.1.trans hp.2))

theorem Inputs.rounded (r : Inputs x T v U F A G) (hv : v < 1)
    (c : Continuous ψ) (i : Integrable ψ) (p : ∀ s, 0 ≤ ψ s) (z : ∀ s, T ≤ s → ψ s = 0)
    (pd : 0 < δ) :
    (∫ q, (1-v)*U q * ψ (q.2 + radius δ x q.1) ∂cylinder x T) ≤
      budget x T A G * (∫ t, ψ t) := by
  let φ (q : Space × ℝ) := tail T ψ (q.2 + radius δ x q.1)
  let a (q : Space × ℝ) := -ψ (q.2 + radius δ x q.1)
  let b (q : Space × ℝ) := a q • fderiv ℝ (radius δ x) q.1
  have ca : Continuous a :=
    (c.comp (continuous_snd.add ((radius_smooth pd x).continuous.comp continuous_fst))).neg
  have cb : Continuous b := ca.smul
    (((radius_smooth pd x).continuous_fderiv (by simp)).comp continuous_fst)
  have der (y s) : HasDerivAt (fun t => φ (y,t)) (a (y,s)) s ∧
      HasFDerivAt (fun w => φ (w,s)) (b (y,s)) y := by
    have h := tail_deriv c T (s + radius δ x y)
    constructor
    · have k := h.comp s ((hasDerivAt_id' s).add_const (radius δ x y))
      rw [mul_one] at k
      exact k
    exact h.comp_hasFDerivAt y (((radius_smooth pd x).differentiable
      (by simp) y).hasFDerivAt.const_add s)
  have f (q) : φ q ∈ Icc 0 (∫ t, ψ t) := tail_bounds i p z _
  obtain ⟨ji,j⟩ := r.law φ a b der ca cb (fun y s _ => (f (y,s)).1)
    (fun y => tail_zero z (le_add_of_nonneg_right ((norm_nonneg _).trans (radius_ge pd x y))))
    (fun y s hs h => tail_zero z
      ((h.trans (radius_ge pd x y)).trans (le_add_of_nonneg_left hs.1)))
  unfold budget
  rw [add_mul]
  refine le_trans ?_ (j.trans (add_le_add (cost r.initial (ae_of_all _ fun y => f (y,0)))
    (cost r.error (ae_of_all _ f))))
  apply integral_mono_of_nonneg (ae_of_all _ fun q =>
    mul_nonneg (mul_nonneg (sub_nonneg.mpr hv.le) (r.pos q)) (p _)) ji
  filter_upwards [r.speed] with q hq
  let B := fderiv ℝ (radius δ x) q.1
  have l : -B (F q) ≤ v*U q :=
    (neg_le_abs _).trans (by
      rw [← Real.norm_eq_abs]
      exact (B.le_of_opNorm_le (radius_slope pd x q.1) _).trans (by simpa using hq))
  change _ ≤ -(U q * -ψ _ + -ψ _ * B (F q))
  nlinarith [mul_le_mul_of_nonneg_right l (p (q.2 + radius δ x q.1))]

end PlasmaLean.Circular.Construction.Flow.Persist.Lateral
