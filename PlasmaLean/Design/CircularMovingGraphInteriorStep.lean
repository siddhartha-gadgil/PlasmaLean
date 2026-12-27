/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphInteriorExact
public import PlasmaLean.Design.CircularMovingCommonSixTube

/-! # Uniform Newton estimates without an invariant reference curve -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow
open Set Filter Topology Fields MeasureTheory Real
open scoped Interval
open PolynomialField Vacuum Design.RationalStellarator Real Rotation
open Harmonic Axis Control Forms Contract CircleEquation
open PlasmaLean.Circular.CoilControl.Newton

open PhaseData Stress Metric Persist

namespace Persist.InteriorSeed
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



private theorem near_steps {N Ω d : ℝ}
    (h : HolPatch S T ρ P q) (area : Preserves S T ρ)
    (low : ∀ t, deriv H t ∈ Icc (1/4:ℝ) 3) (high : ∀ t, |deriv I t| ≤ N)
    (sg : |σ| = 1) (pc : 0 < c)
    (vert : ∀ x ∈ S, c < σ * deriv (fun t => (T (x.1,t)).1) x.2)
    (pg : 0 < γ) (pd : 0 < d) (md : d ≤ 1/8) (tm : N+8 ≤ M)
    (stay : ∀ t x, dist x (H t,I t) ≤ d → x ∈ S)
    (patch : ∀ t : ℝ, ∀ y ∈ closedBall (center H I t) (2*M*d), RotationSeries.Patch P q y M)
    (defect : ∀ t, ‖P (center H I t) - center H I (t+Ω)‖ ≤ d) :
    ∀ Y v E, 0 < v → Trial P Y q H I Ω γ M v d E →
      StepData P Y q Ω v M (commonShear M γ c) γ E (M/γ) d ∧ Reality P Y q := by
  have pn := (abs_nonneg _).trans (high 0)
  have hm : 1 ≤ M := by linarith
  have pm := zero_lt_one.trans_le hm
  let D := 2*M*d
  have half : d ≤ D/2 := by unfold D; nlinarith
  have tiny : M*d ≤ D/2 := by unfold D; linarith
  intro Y w e pw' x
  have inside (t : ℝ) : ((Y t).1.re,(Y t).2.re) ∈ S := by
    apply stay t
    have e := (x.near pw').1 t
    rw [Prod.dist_eq,max_le_iff]
    simpa [Real.dist_eq,embedPoint] using And.intro
      ((Complex.abs_re_le_norm _).trans ((norm_fst_le _).trans e))
      ((Complex.abs_re_le_norm _).trans ((norm_snd_le _).trans e))
  apply fixed_shear h area low sg pc vert pg hm Y Ω w d e (M/γ) d pw' md inside x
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
    have lip := (convex_closedBall (center H I z.re) D).norm_image_sub_le_of_norm_fderiv_le
      (fun y hy => (patch _ _ hy).dp) (fun y hy => (patch _ _ hy).ret)
      (Metric.mem_closedBall_self (by positivity))
      (show Y z ∈ Metric.closedBall _ D from Metric.mem_closedBall.mpr
        (by rw [dist_eq_norm]; exact (x.close z hz).trans (by linarith)))
    have cp : P (Y z) ∈ closedBall (center H I (z.re + Ω)) D := by
      rw [mem_closedBall,dist_eq_norm]
      refine (norm_sub_le_norm_sub_add_norm_sub _ (P (center H I z.re)) _).trans ?_
      exact (add_le_add (lip.trans (mul_le_mul_of_nonneg_left (x.close z hz) pm.le))
        (defect z.re)).trans (by linarith)
    have cy : Y (z+Ω) ∈ closedBall (center H I (z.re + Ω)) D := by
      rw [mem_closedBall,dist_eq_norm]
      simpa [center] using (x.close (z+Ω) (by simpa using hz)).trans (show d ≤ D by linarith)
    exact (convex_closedBall _ D).norm_image_sub_le_of_norm_fderiv_le
      (fun y hy => (patch _ _ hy).dq) (fun y hy => (patch _ _ hy).grad) cy cp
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




/-- Once the analytic patch radius and bound are fixed, all nearby vacuum
returns have common step estimates, independently of the residual tolerance. -/
theorem uniform_steps {p : Poly} (s : InteriorSeed p) {a C : ℝ}
    (ah : AnalyticOnNhd ℝ H univ) (dh : ∀ t, H (t+2*π) = H t + 2*π)
    (low : ∀ t, deriv H t ∈ Icc (1/2:ℝ) (3/2))
    (eq : ∀ t, I t = s.f (H t)) (pg : 0 < γ) (pa : 0 < a) (pc : 0 < C) :
    ∃ M d : ℝ, 1 ≤ M ∧ C ≤ M ∧ 0 < d ∧ d ≤ 1/8 ∧ d ≤ a ∧
      ∀ {B P q Ω}, s.Dynamics B →
        HolPatch (band s.f s.r) (s.lift B) (area s.d B) P q →
        (∀ t : ℝ, ∀ y ∈ closedBall (embedPoint (t,s.f t)) a, RotationSeries.Patch P q y C) →
        (∀ t, ‖P (center H I t) - center H I (t+Ω)‖ ≤ d) →
        ∀ Y v E, 0 < v → Trial P Y q H I Ω γ M v d E →
          StepData P Y q Ω v M (commonShear M γ s.c) γ E (M/γ) d ∧ Reality P Y q := by
  have ai : AnalyticOnNhd ℝ I univ := by
    rw [show I = s.f ∘ H from funext eq]
    exact fun t _ => (s.af _ trivial).comp (ah t trivial)
  have pi : Function.Periodic I (2*π) := fun t => by rw [eq,dh,s.pf,eq]
  obtain ⟨N,high⟩ := height_bound ai pi
  obtain ⟨δ,pδ,stay⟩ := stay_real (H := H) (I := I) (band_open s.af.continuous s.r)
    (fun y => by simp [band,s.pf y.1]) (ah.continuous.prodMk ai.continuous)
    (fun t => by simp [dh,pi t]) (fun t => by simp [band,eq,s.rad])
  let M := max (N+8) C
  have cm : C ≤ M := le_max_right _ _
  have nm : N+8 ≤ M := le_max_left _ _
  have pm : 0 < M := pc.trans_le cm
  have hm : 1 ≤ M := by linarith [(abs_nonneg _).trans (high 0)]
  let d := min (min δ (1/8)) (min a (a/(2*M)))
  have pd : 0 < d := by unfold d; positivity
  have md : d ≤ 1/8 := min_le_of_left_le (min_le_right _ _)
  have dd : d ≤ δ := min_le_of_left_le (min_le_left _ _)
  have da : 2*M*d ≤ a := (le_div_iff₀' (by positivity : 0 < 2*M)).mp
    (show d ≤ a/(2*M) from min_le_of_right_le (min_le_right _ _))
  refine ⟨M,d,hm,cm,pd,md,min_le_of_right_le (min_le_left _ _),?_⟩
  intro B P q Ω dyn h patch defect Y v E pv tr
  apply near_steps h dyn.2.2.2.2 _ high s.sg s.pc
    (fun x hx => (dyn.2.2.2.1 x hx).2.2.2.2) pg pd md nm
    (fun t x hx => stay t x (hx.trans dd)) _ defect Y v E pv tr
  · intro t
    exact ⟨(by norm_num : (1/4:ℝ) ≤ 1/2).trans (low t).1,
      (low t).2.trans (by norm_num)⟩
  · intro t y hy
    unfold center at hy
    rw [eq] at hy
    exact (patch _ _ (closedBall_subset_closedBall da hy)).mono cm

end Persist.InteriorSeed
end PlasmaLean.Circular.Construction.Flow
