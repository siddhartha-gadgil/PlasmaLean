/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingCommonSixPin

/-! # Uniform constants for restarting the analytic rotation iteration -/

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

open RotationSeries


private theorem common_tangent {H I : ℝ → ℝ} {N : ℝ} (h : ∀ t, deriv H t ∈ Icc (1/4:ℝ) 3)
    (i : ∀ t, |deriv I t| ≤ N) :
    let T := N+8
    ∀ {P X q Ω γ M w d e}, Trial P X q H I Ω γ M w d e → d ≤ 1/8 →
      ∀ z : ℂ, |z.im| < w →
        (deriv X z).1 ≠ 0 ∧ ‖(deriv X z).1⁻¹‖ ≤ T ∧ ‖deriv X z‖ ≤ T := by
  have pn := (abs_nonneg _).trans (i 0)
  intro T P X q Ω γ M w d e x sm z hz
  have close := (x.slope z hz).trans sm
  have lo := (Complex.abs_re_le_norm _).trans ((norm_fst_le _).trans close)
  simp only [Prod.fst_sub,embedPoint,Complex.sub_re,Complex.ofReal_re] at lo
  obtain ⟨l,u⟩ := h z.re
  have b : 1/8 ≤ ‖(deriv X z).1‖ := by
    linarith [(abs_le.mp lo).1,Complex.re_le_norm (deriv X z).1]
  refine ⟨norm_pos_iff.mp (by linarith),?_,?_⟩
  · rw [norm_inv]
    have inv := one_div_le_one_div_of_le (by norm_num : (0:ℝ) < 1/8) b
    rw [one_div] at inv
    linarith
  · apply (norm_le_norm_sub_add (deriv X z) (embedPoint (deriv H z.re,deriv I z.re))).trans
    refine (add_le_add close (le_refl _)).trans ?_
    simp only [embedPoint,Prod.norm_def,Complex.norm_real,Real.norm_eq_abs]
    rw [abs_of_nonneg (show 0 ≤ deriv H z.re by linarith),add_comm,← le_sub_iff_add_le]
    exact max_le (by linarith) (by linarith [i z.re])


def commonShear (M γ c : ℝ) := max (M^4/γ) (γ/(c/M^3))

variable {S : Set Plane} {T : Plane → Plane} {ρ : Plane → ℝ}
  {P : Angles → Angles} {q : Angles → ℂ} {H I : ℝ → ℝ} {γ M c σ : ℝ}

private theorem fixed_shear (h : HolPatch S T ρ P q) (area : Preserves S T ρ)
    (low : ∀ t, deriv H t ∈ Icc (1/4:ℝ) 3) (sg : |σ| = 1) (pc : 0 < c)
    (vert : ∀ x ∈ S, c < σ * deriv (fun t => (T (x.1,t)).1) x.2)
    (pg : 0 < γ) (hm : 1 ≤ M) :
    let K := commonShear M γ c
    ∀ (Y : ℂ → Angles) (Ω w d e J R : ℝ), 0 < w → d ≤ 1/8 →
      (∀ t : ℝ, ((Y t).1.re,(Y t).2.re) ∈ S) → Trial P Y q H I Ω γ M w d e →
      Tube P Y q Ω w M γ J R → StepData P Y q Ω w M K γ e J R ∧ Reality P Y q := by
  have pm := zero_lt_one.trans_le hm
  let K := max (M^4/γ) (γ/(c/M^3))
  have pk : 0 < K := (div_pos (pow_pos pm _) pg).trans_le (le_max_left _ _)
  have hi : M^4 ≤ γ*K := (div_le_iff₀' pg).mp (le_max_left _ _)
  have lo : γ/K ≤ c/M^3 :=
    (div_le_iff₀' pk).mpr ((div_le_iff₀ (by positivity : 0 < c/M^3)).mp (le_max_right _ _))
  have nz : σ ≠ 0 := by intro e; simp [e] at sg
  have sign : Real.sign σ = σ := by
    rcases lt_or_gt_of_ne nz with n|p
    · rw [abs_of_neg n] at sg
      rw [Real.sign_of_neg n]
      linarith
    · rw [abs_of_pos p] at sg
      rw [Real.sign_of_pos p,sg]
  intro _ Y Ω w d e J R pw md inside x u
  obtain ⟨re,bd⟩ := signed_trial h area low pc vert pw md inside x u.toGeometry
  exact ⟨⟨u.toGeometry,x.periods,pk,u.pj,u.pr,u.dq,u.tube,
    fun _ hz => (u.shear_bound hz).trans hi,lo.trans (u.mean pw nz (by rw [sign]; exact bd)),
    x.small⟩,re⟩


theorem common_six {X : ℂ → Angles} {N Ω w d C : ℝ}
    (h : HolPatch S T ρ P q) (area : Preserves S T ρ)
    (hit : IntersectionData T H I)
    (low : ∀ t, deriv H t ∈ Icc (1/4:ℝ) 3) (high : ∀ t, |deriv I t| ≤ N)
    (sg : |σ| = 1) (pc : 0 < c)
    (vert : ∀ x ∈ S, c < σ * deriv (fun t => (T (x.1,t)).1) x.2)
    (pg : 0 < γ) (pw : 0 < w) (pd : 0 < d) (md : d ≤ 1/8) (tm : N+8 ≤ M)
    (re : ∀ t : ℝ, X t = center H I t)
    (base : Trial P X q H I Ω γ M w (d/2) 0)
    (rot : ∀ t, T (H t,I t) = (H (t+Ω),I (t+Ω)))
    (lip : ∀ ω u : ℝ, ‖center H I (u+ω) - center H I (u+Ω)‖ ≤ C*|ω-Ω|)
    (stay : ∀ t x, dist x (H t,I t) ≤ d → x ∈ S)
    (patch : ∀ t : ℝ, ∀ y ∈ closedBall (center H I t) (2*M*d), RotationSeries.Patch P q y M) :
    CommonSix T H I Ω γ M (commonShear M γ c) w := by
  have pn := (abs_nonneg _).trans (high 0)
  have hm : 1 ≤ M := by linarith
  have pm := zero_lt_one.trans_le hm
  let D := 2*M*d
  have half : d ≤ D/2 := by unfold D; nlinarith
  have tiny : M*d ≤ D/2 := by unfold D; linarith
  refine ⟨hit,hm,pg,pw,P,q,X,M/γ,d,d,C,h.agree,re,pd,pd,md,base,?_⟩
  intro Y ω w e pw' small x
  have inside (t : ℝ) : ((Y t).1.re,(Y t).2.re) ∈ S := by
    apply stay t
    have e := (x.near pw').1 t
    rw [Prod.dist_eq,max_le_iff]
    simpa [Real.dist_eq,embedPoint] using And.intro
      ((Complex.abs_re_le_norm _).trans ((norm_fst_le _).trans e))
      ((Complex.abs_re_le_norm _).trans ((norm_snd_le _).trans e))
  apply fixed_shear h area low sg pc vert pg hm Y ω w d e (M/γ) d pw' md inside x
  have atY (z : ℂ) (hz : |z.im| < w) : Patch P q (Y z) M :=
    patch z.re _ (Metric.mem_closedBall.mpr (by
      rw [dist_eq_norm]; exact (x.close z hz).trans (by linarith)))
  have tan := common_tangent low high x md
  refine ⟨⟨hm,x.hol,fun z hz => (atY z hz).dp,fun z hz => (tan z hz).1,
    fun z hz => (atY z hz).nz,fun z hz => (tan z hz).2.2.trans tm,
    fun z hz => (atY z hz).den,fun z hz => (tan z hz).2.1.trans tm,
    fun z hz => (atY z hz).inv,fun z hz => (atY z hz).ret,fun z hz => (atY z hz).law,?_⟩,
    (div_pos pm pg).le,pd,fun z hz => (atY z hz).dq,?_⟩
  · intro z hz
    have eq : P (center H I z.re) = center H I (z.re+Ω) := by
      unfold center
      rw [h.agree,rot]
    refine patch_variation (d := d+d) (patch _) (patch _) eq pm.le (by linarith)
      (by rw [mul_add]; linarith) ((x.close z hz).trans (by linarith)) ?_
    apply (norm_sub_le_norm_sub_add_norm_sub _ (center H I (z.re+ω)) _).trans
    exact add_le_add (by simpa [center] using x.close (z+ω) (by simpa using hz))
      ((lip ω z.re).trans small)
  · intro z hz y hy
    have cy : y ∈ Metric.closedBall (center H I z.re) D := by
      rw [Metric.mem_closedBall,dist_eq_norm]
      have dy := Metric.mem_closedBall.mp hy
      rw [dist_eq_norm] at dy
      exact (norm_sub_le_norm_sub_add_norm_sub _ (Y z) _).trans
        ((add_le_add dy (x.close z hz)).trans (by linarith))
    have a := patch _ _ cy
    rw [mul_div_cancel₀ _ pg.ne']
    exact ⟨a.dp,a.dd,a.second⟩


end Persist
end PlasmaLean.Circular.Construction.Flow
