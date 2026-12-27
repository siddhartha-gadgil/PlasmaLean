/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelColumnSquareParts
public import PlasmaLean.Design.CircularMovingGraphRelColumnHarmonicSquare

/-! # Spatially compact annular multipliers -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Column.Change
open Fields MeasureTheory Set Filter Topology Real Metric Planar
open scoped RealInnerProductSpace ContDiff NNReal Convolution
open Rel.Kernel

namespace Harmonic
open AngleTest

variable {α B R b : ℝ} {χ f : Y → ℝ} {u : ℝ → ℝ} {E : ℝ → Space}

/-- A smooth multiplier supported in a compact part of a momentum annulus.
Its dependence on the normal coordinate is arbitrary. -/
structure Annulus (b R : ℝ) (χ : Y → ℝ) : Prop where
  pos : 0 < b
  bound : 0 ≤ R
  smooth : ContDiff ℝ ∞ χ
  compact : HasCompactSupport χ
  radial : SpinFree χ
  nonneg : ∀ y, 0 ≤ χ y
  off : ∀ y, ‖y.2‖ < b → χ y = 0
  cap : ∀ y, R < ‖y.2‖ → χ y = 0

structure Profile (u : ℝ → ℝ) : Prop where
  smooth : ∀ r, 0 < r → ContDiffAt ℝ ∞ u r
  pos : ∀ r, 0 < r → 0 ≤ u r
  slope : ∀ r, 0 < r → |deriv u r/r| * r^2 ≤ 3*u r

theorem inverse_profile (ε : ℝ) : Profile (singular ε) := by
  refine ⟨?_,fun r t => div_nonneg (Compensated.wp ε r) t.le,fun _ t => singular_slope ε t⟩
  intro r t
  exact ((contDiffAt_const.add (contDiffAt_id.pow 2)).inv
    (show ε^2+r^2 ≠ 0 by positivity)).div contDiffAt_id t.ne'

theorem floor_profile : Profile (fun r => r⁻¹) := by
  refine ⟨fun r t => contDiffAt_id.inv t.ne',fun r t => (inv_pos.mpr t).le,?_⟩
  intro r t
  erw [((hasDerivAt_id' r).inv t.ne').deriv]
  rw [abs_div,abs_of_pos t,abs_div,abs_neg,abs_one,abs_of_nonneg (sq_nonneg _)]
  field_simp
  norm_num

def weight (χ : Y → ℝ) (u : ℝ → ℝ) (y : Y) := beta y.1 * χ y * u ‖y.2‖

theorem weight_compact (h : Annulus b R χ) (u : ℝ → ℝ) :
    HasCompactSupport (weight χ u) :=
  h.compact.mul_left.mul_right

theorem weight_smooth (h : Annulus b R χ)
    (d : ∀ r, 0 < r → ContDiffAt ℝ ∞ u r) : ContDiff ℝ ∞ (weight χ u) := by
  rw [contDiff_iff_contDiffAt]
  intro y
  by_cases e : y.2 = 0
  · have t : ∀ᶠ x : Y in 𝓝 y, ‖x.2‖ < b :=
      continuous_snd.norm.continuousAt.eventually (gt_mem_nhds (by simpa [e] using h.pos))
    exact (contDiffAt_const (c := (0:ℝ))).congr_of_eventuallyEq
      (t.mono fun x hx => by simp [weight,h.off _ hx])
  have v : ContDiffAt ℝ ∞ (fun x : Y => ‖x.2‖) y := contDiffAt_snd.norm ℝ e
  exact ((beta_smooth.comp contDiff_fst).contDiffAt.mul h.smooth.contDiffAt).mul
    ((d _ (norm_pos_iff.mpr e)).comp y v)

theorem weight_pos (h : Annulus b R χ) (p : Profile u) (y : Y) : 0 ≤ weight χ u y := by
  by_cases t : ‖y.2‖ < b
  · simp [weight,h.off _ t]
  exact mul_nonneg (mul_nonneg (beta_pos _).le (h.nonneg _)) (p.pos _ (h.pos.trans_le (not_lt.mp t)))

theorem truncate (s : HasCompactSupport χ) (cf : ContDiff ℝ ∞ f) :
    ∃ F : Y → ℝ, ContDiff ℝ ∞ F ∧ HasCompactSupport F ∧ ∀ y, χ y ≠ 0 → F =ᶠ[𝓝 y] f := by
  obtain ⟨r,hr⟩ := s.isCompact.isBounded.subset_ball (0:Y)
  let k : ContDiffBump (0:Y) := ⟨|r|+1,|r|+2,by positivity,by linarith⟩
  refine ⟨fun x => k x * f x,k.contDiff.mul cf,k.hasCompactSupport.mul_right,?_⟩
  intro y hy
  filter_upwards [isOpen_ball.mem_nhds (hr (subset_tsupport χ hy))] with x hx
  rw [k.one_of_mem_closedBall (le_trans (mem_ball.mp hx).le
    (show r ≤ |r|+1 by linarith [le_abs_self r])),one_mul]

theorem Profile.smooth_slope (d : Profile u) (r : ℝ) (pr : 0 < r) :
    ContDiffAt ℝ ∞ (radialSlope u) r :=
  ((d.smooth r pr).derivWithin (by simp)).div contDiffAt_id pr.ne'

/-- Applies to the inverse-cube regularization via `inverse_profile ε`
and to the entropy floor via `floor_profile`. -/
theorem compact_estimate (h : Annulus b R χ) (d : Profile u) (cf : ContDiff ℝ ∞ f)
    (e : Measurable E) (j : ∀ᵐ z, ‖E z‖ ≤ B) (a : 0 < α) :
    |∫ y : Y, weight χ (radialSlope u) y * ⟪y.2,E y.1⟫ * f y^2| ≤
      ((∫ y, dissipation α (weight χ u) f y) +
        27*B^2*R/α * (∫ y, weight χ u y * f y^2))/2 := by
  obtain ⟨F,c,s,eq⟩ := truncate h.compact cf
  have t : ∀ y, weight χ (radialSlope u) y * ⟪y.2,E y.1⟫ * f y^2 =
      weight χ (radialSlope u) y * ⟪y.2,E y.1⟫ * F y^2 := by
    intro y
    by_cases g : χ y = 0
    · simp [weight,g]
    rw [(eq _ g).eq_of_nhds]
  have v : ∀ y, weight χ u y * f y^2 = weight χ u y * F y^2 := by
    intro y
    by_cases g : χ y = 0
    · simp [weight,g]
    rw [(eq _ g).eq_of_nhds]
  have m : ∀ y, dissipation α (weight χ u) f y = dissipation α (weight χ u) F y := by
    intro y
    by_cases g : χ y = 0
    · simp [dissipation,weight,g]
    simp only [dissipation,rotation,(eq _ g).fderiv_eq]
  simp_rw [t,v,m]
  refine estimate c s (weight_smooth h d.smooth_slope) ?_ e j a h.bound h.pos
    (weight_smooth h d.smooth).continuous (weight_pos h d) ?_ ?_ ?_
  · intro z p q l
    simp [weight,l,h.radial z p q l]
  · intro y hy
    simp [weight,h.off _ hy]
  · intro y
    by_cases k : ‖y.2‖ < b
    · simp [weight,h.off _ k]
    have q := mul_nonneg (beta_pos y.1).le (h.nonneg y)
    rw [weight,weight,abs_mul,abs_of_nonneg q,radialSlope]
    linarith only [mul_le_mul_of_nonneg_left (d.slope _ (h.pos.trans_le (not_lt.mp k))) q]
  intro y hy
  by_contra! l
  exact hy (by simp [weight,h.cap _ l])

end Harmonic
end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Column.Change
