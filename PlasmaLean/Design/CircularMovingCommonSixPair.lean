/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingCommonSix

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


def CommonSix (T : Plane → Plane) (H I : ℝ → ℝ) (Ω γ M K w : ℝ) :=
  IntersectionData T H I ∧ 1 ≤ M ∧ 0 < γ ∧ 0 < w ∧
  ∃ (P : Angles → Angles) (q : Angles → ℂ) (X : ℂ → Angles) (J R d C : ℝ),
    (∀ x, P (embedPoint x) = embedPoint (T x)) ∧ (∀ t : ℝ, X t = center H I t) ∧
    0 < R ∧ 0 < d ∧ d ≤ 1/8 ∧ Trial P X q H I Ω γ M w (d/2) 0 ∧
    ∀ (Y : ℂ → Angles) (ω v e : ℝ), 0 < v → C*|ω-Ω| ≤ d →
      Trial P Y q H I ω γ M v d e → StepData P Y q ω v M K γ e J R ∧ Reality P Y q

variable {T : Plane → Plane} {H I : ℝ → ℝ} {Ω γ ε M K w N : ℝ}

def pairCost (M K w γ N : ℝ) :=
  restartCost M K (2*M^4*(4+N)/γ) (w/3)

theorem CommonSix.close (prep : CommonSix T H I Ω γ M K w)
    (ai : AnalyticOnNhd ℝ I univ) (pi : Function.Periodic I (2*π))
    (low : ∀ t, deriv H t ∈ Icc (1/4:ℝ) 3) (high : ∀ t, |deriv I t| ≤ N) (pe : 0 < ε) :
    let b := w/3
    let D := pairCost M K w γ N
    let A := 4+N
    ∀ᶠ p : Plane in 𝓝 (Ω,Ω),
      p.1/(2*π) ∈ CoilControl.retained γ 6 → p.2/(2*π) ∈ CoilControl.retained γ 6 →
      ∃ Y Z, StripLift T H I p.1 ε b Y ∧ StripLift T H I p.2 ε b Z ∧
        (∀ z : ℂ, |z.im| < b → ‖deriv Y z‖ ≤ A ∧ ‖deriv Z z‖ ≤ A) ∧
        ∀ z : ℂ, |z.im| < b → ‖Z z-Y z‖ ≤ D*|p.2-p.1| := by
  obtain ⟨hit,hm,pg,pw,P,q,X,J,R,d,C,agree,re,pr,pd,sd,base,uniform⟩ := prep
  intro b D A
  have pn := (abs_nonneg _).trans (high 0)
  have pa : 0 < A := by unfold A; positivity
  have pb : 0 < b := by unfold b; positivity
  have bound {Y : ℂ → Angles} {ν l s e : ℝ} (a : Trial P Y q H I ν γ M l s e)
      (sm : s ≤ 1) (z : ℂ) (hz : |z.im| < l) : ‖deriv Y z‖ ≤ A := by
    refine (norm_le_norm_sub_add _ _).trans ((add_le_add ((a.slope z hz).trans sm) (le_refl _)).trans ?_)
    simp only [embedPoint,Prod.norm_def,Complex.norm_real,Real.norm_eq_abs,A]
    have h := low z.re
    rw [← le_sub_iff_add_le',max_le_iff,abs_le]
    exact ⟨⟨by linarith [h.1],by linarith [h.2]⟩,by linarith [high z.re]⟩
  obtain ⟨δ,pδ,next⟩ := fixed_restart hit agree hm pg pr pd pb
    (show 0 ≤ 2*M^4*A/γ by positivity) uniform
  have pD : 0 < D := restartCost_pos _ _ _ pb
  have ft : Tendsto (fun p : Plane => (Ω,p.1)) (𝓝 (Ω,Ω)) (𝓝 (Ω,Ω)) :=
    continuousAt_const.prodMk_nhds continuousAt_fst
  let u := min (1/8) ε
  have pu : 0 < u := by unfold u; positivity
  have sm : ∀ᶠ p : Plane in 𝓝 (Ω,Ω), D*|p.1-Ω| < δ ∧ D*|p.1-Ω|+D*|p.2-p.1| < u :=
    ((show Continuous (fun p : Plane => D*|p.1-Ω|) by fun_prop).continuousAt.eventually
      (gt_mem_nhds (by simp [pδ]))).and
    ((show Continuous (fun p : Plane => D*|p.1-Ω|+D*|p.2-p.1|) by fun_prop).continuousAt.eventually
      (gt_mem_nhds (by simp [pu])))
  filter_upwards [ft.eventually next,next,sm] with p f g small
  intro hf hg
  have x := base.retarget pg hm (bound base (by linarith)) p.1
  have x' := x.restrict_width (show (b+b)+b ≤ w by unfold b; linarith)
  obtain ⟨Y,y,ny,ey⟩ := f hf (s := d-d/4) (show 0 < b+b by positivity)
    (by linarith) (by linarith) pδ.le (x'.weaken (by linarith)) (x.close_zero pw re)
  simp only [zero_add] at ny
  obtain ⟨Z,z,nz,ez⟩ := g hg (s := d) pb (by linarith) le_rfl small.1.le
    (y.retarget pg hm (bound y (by linarith)) p.2) ny
  have lift {U : ℂ → Angles} {ω a l s : ℝ} (pl : b ≤ l) (ha : a ≤ u)
      (tr : Trial P U q H I ω γ M l s 0) (cl : CloseGraph U H I a)
      (rot : ∀ z : ℂ, |z.im| < l → P (U z) = U (z+ω)) : StripLift T H I ω ε b U := by
    obtain ⟨ax,dx,lw,eq,near⟩ := real_lift agree low ai pi (pb.trans_le pl)
      (ha.trans (min_le_left _ _)) tr cl rot
    have le := ha.trans (min_le_right _ _)
    exact ⟨⟨ax,dx,lw,eq,fun t => ⟨(near t).1.trans le,(near t).2.trans le⟩⟩,tr.real,
      fun v hv => tr.hol v (hv.trans_le pl)⟩
  exact ⟨Y,Z,lift (by linarith) ((le_add_of_nonneg_right (mul_nonneg pD.le
      (abs_nonneg _))).trans small.2.le) y ny (fun v hv => (ey v hv).1),
    lift le_rfl small.2.le z nz (fun v hv => (ez v hv).1),
    fun v hv => ⟨bound y (by linarith) v (by linarith),bound z (by linarith) v hv⟩,
    fun v hv => (ez v hv).2⟩

end Persist

end PlasmaLean.Circular.Construction.Flow
