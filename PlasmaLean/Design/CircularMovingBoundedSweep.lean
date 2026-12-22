/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingSweepInside
public import PlasmaLean.Design.CircularMovingFlowShort

/-! # A common complex neighborhood for sweeping bounded launches -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow
open Set Filter Topology Fields MeasureTheory Real
open scoped Interval
open PolynomialField Vacuum Design.RationalStellarator Real Rotation
open Harmonic Axis Control Forms Contract CircleEquation
open PlasmaLean.Circular.CoilControl.Newton

namespace Persist
open Metric PhaseData Stress

variable {p : Poly} {F : Flow p (2*π)} {R z : ℝ → ℝ → ℝ} {ι : ℝ}
  {V : Set Space} {B : Space → Space} {σ c τ β x : ℝ}
  {f : ℝ → ℝ} {r : ℝ} {H : ℝ ≃o ℝ} {d : SectionWitness F R z ι}

open CoilControl

open RotationSeries

open PlasmaLean.Circular.Construction.Flow.Cauchy


variable {E : Type} [NormedAddCommGroup E] {W : Set ℝ} {U : Set Angles}
  {Y : ℝ → ℂ → Angles} {γ b D δ : ℝ} {T : Plane → Plane}

theorem sweep_tube {b A K ρ : ℝ} (pb : 0 < b) (pa : 0 < A) (pk : 0 < K) (pr : 0 < ρ) :
    ∃ h : ℝ, 0 < h ∧ h ≤ 1 ∧
    ∀ (Y : ℂ → Angles) (y : ℝ), |y| ≤ K →
      (∀ t : ℂ, |t.im| < b → DifferentiableAt ℂ Y t) →
      (∀ t : ℂ, |t.im| < b → ‖deriv Y t‖ ≤ A) →
      ∀ (q : Plane) (z : Angles), z ∈ ball (embedPoint q) h →
      |((y:ℂ)*z.2-z.1).im| < b ∧
      (z.2,Y (y*z.2-z.1)) ∈ ball ((q.2:ℂ),Y (y*(q.2:ℂ)-q.1)) ρ := by
  let h := min 1 (min ρ (min b (ρ/A)/(K+1)))
  have ph : 0 < h := by unfold h; positivity
  refine ⟨h,ph,min_le_left _ _,?_⟩
  intro Y y hy dy sl q z hz
  rw [mem_ball,dist_eq_norm,Prod.norm_def,max_lt_iff] at hz
  have hρ : h ≤ ρ := (min_le_right _ _).trans (min_le_left _ _)
  have small : (K+1)*h ≤ min b (ρ/A) := by
    rw [mul_comm,← le_div_iff₀ (by positivity : 0 < K+1)]
    exact (min_le_right _ _).trans (min_le_right _ _)
  let w : ℂ := y*(q.2:ℂ)-q.1
  have real : w.im = 0 := by simp [w]
  have close : ‖(y:ℂ)*z.2-z.1-w‖ < min b (ρ/A) := by
    rw [show (y:ℂ)*z.2-z.1-w = y*(z.2-q.2)-(z.1-q.1) by unfold w; ring]
    apply lt_of_lt_of_le _ small
    apply lt_of_le_of_lt (norm_sub_le _ _)
    rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,add_mul,one_mul]
    exact add_lt_add (lt_of_le_of_lt (mul_le_mul_of_nonneg_right hy (norm_nonneg _))
      (mul_lt_mul_of_pos_left hz.2 pk)) hz.1
  have im : |((y:ℂ)*z.2-z.1).im| < b := by
    have e := (Complex.abs_im_le_norm _).trans_lt (lt_min_iff.mp close).1
    rwa [Complex.sub_im,real,sub_zero] at e
  refine ⟨im,?_⟩
  rw [mem_ball,dist_eq_norm,Prod.norm_def,max_lt_iff]
  refine ⟨hz.2.trans_le hρ,?_⟩
  have cv : Convex ℝ {t : ℂ | |t.im| < b} := by
    rw [show {t : ℂ | |t.im| < b} = Complex.imCLM ⁻¹' Ioo (-b) b by
      ext t; exact abs_lt (a := t.im) (b := b)]
    exact (convex_Ioo _ _).linear_preimage Complex.imCLM.toLinearMap
  have rw' : |w.im| < b := by simpa [real] using pb
  exact (cv.norm_image_sub_le_of_norm_deriv_le dy sl
    (show w ∈ {t : ℂ | |t.im| < b} from rw') im).trans_lt
    (by rw [mul_comm]; exact (lt_div_iff₀ pa).mp (lt_min_iff.mp close).2)


theorem sweep_domain {A K ρ : ℝ}
    (pb : 0 < b) (pa : 0 < A) (pk : 0 < K) (pr : 0 < ρ) :
    ∃ u : ℝ, 0 < u ∧ u ≤ 1 ∧
    ∀ {p : Poly} {F : Flow p (2*π)} {R z : ℝ → ℝ → ℝ} {ι : ℝ}
      {d : SectionWitness F R z ι} {x γ r D δ : ℝ} {T : Plane → Plane}
      {H : ℝ ≃o ℝ} {f : ℝ → ℝ} {Y : ℝ → ℂ → Angles} {W : Set ℝ} {S : Set (ℂ × Angles)},
    PinnedStrip T H f (offset d x) γ r b D δ Y →
    (∀ y ∈ W, |offset d y-offset d x| < δ ∧ offset d y/(2*π) ∈ retained γ 6) →
    (∀ y ∈ W, ∀ t : ℂ, |t.im| < b → ‖deriv (Y (offset d y)) t‖ ≤ A) →
    (∀ y ∈ W, |y| ≤ K) →
    (∀ y ∈ W, ∀ q ∈ box, ball ((q.2:ℂ),sweepArg d Y y (embedPoint q)) ρ ⊆ S) →
    ∀ y ∈ W, ∀ z ∈ thickening u (embedPoint '' box),
      |((y:ℂ)*z.2-z.1).im| < b ∧ (z.2,sweepArg d Y y z) ∈ S := by
  obtain ⟨u,pu,le,run⟩ := sweep_tube pb pa pk pr
  refine ⟨u,pu,le,?_⟩
  intro p F R z₀ ι d x γ r D δ T H f Y W S pin win sl freq near y hy z hz
  obtain ⟨_,⟨q,hq,rfl⟩,hz⟩ := mem_thickening_iff.mp hz
  have res := run (Y (offset d y)) y (freq y hy)
    (fun t ht => (pin.2.1 _ (win y hy)).1.2.2 t ht) (sl y hy) q z hz
  exact ⟨res.1,near y hy q hq res.2⟩

end Persist
end PlasmaLean.Circular.Construction.Flow
