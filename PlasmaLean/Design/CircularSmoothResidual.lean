/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularSmoothStrip
public import PlasmaLean.Design.CircularSmoothFit

/-! # From a real graph approximation to a ninth-order strip residual -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.RotationSeries
open Filter Topology Metric CircleEquation PlasmaLean.Circular.CoilControl.Newton

theorem Extension.approx {τ s r : ℝ} {E : Plane → Plane} {g : InvariantGraph τ s r E}
    {P : Angles → Angles} {q : Angles → ℂ} (h : Extension g P q) (input : CircleInput τ s r E)
    (fit : ∀ δ : ℝ, 0 < δ → ∃ C : ℝ, 0 < C ∧ ∀ᶠ n in atTop, ∃ X, GraphFit g C δ n X)
    (δ : ℝ) (pd : 0 < δ) : Approximation g P δ := by
  obtain ⟨D,B,pD,cover⟩ := h.cover input
  obtain ⟨C,pc,approx⟩ := fit (min δ D) (lt_min pd pD)
  have pb : 0 ≤ B := (norm_nonneg _).trans (cover 0 _ (mem_closedBall_self pD.le)).ret
  let K := (B+1)*(C+δ)
  have pk : 0 < K := by unfold K; positivity
  refine ⟨K,pk,mesh_zero.frequently (approx.frequently.mono ?_)⟩
  rintro n ⟨X,x⟩
  let Ω := shift τ s r
  have pn := mesh_pos n
  have wide (z : ℂ) (hz : |z.im| < 7*mesh n) : |z.im| < 32*mesh n := by linarith
  refine ⟨X,fun z _ => x.hol z,x.real,x.per,
    fun z hz => (x.close z (wide z hz)).trans (min_le_left _ _),
    fun z hz => (x.slope z (wide z hz)).trans (min_le_left _ _),?_⟩
  have mem (z : ℂ) (hz : |z.im| < 32*mesh n) :
      X z ∈ closedBall (embedPoint (g.X z.re)) D := by
    rw [mem_closedBall,dist_eq_norm]
    exact (x.close z hz).trans (min_le_right _ _)
  have hol (z : ℂ) (hz : |z.im| < 32*mesh n) :
      DifferentiableAt ℂ (residual P X Ω) z := by
    have tr : DifferentiableAt ℂ (fun w : ℂ => w+Ω) z := by fun_prop
    exact (((cover _ _ (mem z hz)).dp).comp z (x.hol z)).sub ((x.hol _).comp z tr)
  have estimate (z : ℂ) (hz : |z.im| < 32*mesh n) (a : ℝ)
      (left : ‖X z - embedPoint (g.X z.re)‖ ≤ a)
      (right : ‖X (z+Ω) - embedPoint (g.X (z.re+Ω))‖ ≤ a) :
      ‖residual P X Ω z‖ ≤ (B+1)*a := by
    have eq : P (embedPoint (g.X z.re)) = embedPoint (g.X (z.re+Ω)) := by
      rw [h.agree _ (Set.Ioo_subset_Icc_self (g.interior input.2.2.1 _))]
      exact congrArg embedPoint (g.equation z.re)
    have lip := (convex_closedBall (embedPoint (g.X z.re)) D).norm_image_sub_le_of_norm_fderiv_le
      (fun y hy => (cover _ _ hy).dp) (fun y hy => (cover _ _ hy).ret)
      (mem_closedBall_self pD.le) (mem z hz)
    rw [eq] at lip
    rw [residual,add_mul,one_mul]
    refine (norm_sub_le_norm_sub_add_norm_sub _ (embedPoint (g.X (z.re+Ω))) _).trans ?_
    rw [norm_sub_rev _ (X (z+Ω))]
    exact add_le_add (lip.trans (mul_le_mul_of_nonneg_left left pb)) right
  apply strip_interpolate (f := residual P X Ω) pn pk hol
  · intro z hz
    apply estimate z hz
    · exact (x.close z hz).trans ((min_le_left _ _).trans (le_add_of_nonneg_left pc.le))
    · have hz' : |(z+(Ω:ℂ)).im| < 32*mesh n := by simpa using hz
      simpa using (x.close _ hz').trans ((min_le_left _ _).trans (le_add_of_nonneg_left pc.le))
  · intro t
    unfold K
    rw [mul_assoc]
    apply estimate t (by simpa using (show 0 < 32*mesh n by positivity))
    · simpa using (x.error t).trans
        (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right pd.le) (pow_nonneg pn.le 12))
    · simpa using (x.error (t+Ω)).trans
        (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right pd.le) (pow_nonneg pn.le 12))

end PlasmaLean.Circular.Construction.Flow.RotationSeries
