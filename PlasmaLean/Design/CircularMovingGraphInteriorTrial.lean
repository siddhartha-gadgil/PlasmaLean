/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingCommonSixLift
public import PlasmaLean.Design.CircularMovingGraphInteriorThree

/-! # Starting the rotation iteration with a real residual -/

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


private theorem strip_vertical {X : ℂ → Angles} {s A : ℝ}
    (hol : ∀ z : ℂ, |z.im| < s → DifferentiableAt ℂ X z)
    (sl : ∀ z : ℂ, |z.im| < s → ‖deriv X z‖ ≤ A) {z : ℂ} (hz : |z.im| < s) :
    ‖X z-X z.re‖ ≤ A*|z.im| := by
  have cv : Convex ℝ {t : ℂ | |t.im| < s} := by
    rw [show {t : ℂ | |t.im| < s} = Complex.imCLM ⁻¹' Ioo (-s) s by
      ext t; exact abs_lt (a := t.im) (b := s)]
    exact (convex_Ioo _ _).linear_preimage Complex.imCLM.toLinearMap
  have ps := (abs_nonneg _).trans_lt hz
  have u := cv.norm_image_sub_le_of_norm_deriv_le (fun x hx => hol x hx)
    (fun x hx => sl x hx) (show (z.re:ℂ) ∈ {t : ℂ | |t.im| < s} by simp [ps]) hz
  rw [show z-(z.re:ℂ) = (z.im:ℂ)*Complex.I by apply Complex.ext <;> simp,norm_mul] at u
  simpa using u

/-- On the real plane, the lifted residual has its original real norm. -/
theorem residual_embed {S : Set Plane} {T : Plane → Plane} {ρ : Plane → ℝ}
    {P : Angles → Angles} {q : Angles → ℂ}
    (h : HolPatch S T ρ P q) (x y : Plane) :
    ‖P (embedPoint x) - embedPoint y‖ = ‖T x - y‖ := by
  rw [h.agree,← dist_eq_norm,embed_dist,dist_eq_norm]

/-- A sufficiently small real residual gives an initial trial on a fixed
complex strip. The threshold is independent of the perturbed return map. -/
theorem perturb_trial {s A d γ M Ω ε σ : ℝ} {H I : ℝ → ℝ} {X : ℂ → Angles}
    (re : ∀ t : ℝ, X t = center H I t) (per : ∀ z, X (z+2*π) = X z + ((2*π,0):Angles))
    (ps : 0 < s) (pa : 0 < A)
    (hol : ∀ z : ℂ, |z.im| < s → AnalyticAt ℂ X z ∧ ‖deriv X z‖ ≤ A)
    (pd : 0 < d) (pg : 0 < γ) (pm : 0 < M) (pe : 0 < ε) (pw : 0 < σ)
    (ws : 32*σ ≤ s/2) (sd : A*(32*σ) ≤ d/2) (sd' : A/(s/2)*(32*σ) ≤ d/2) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ {S : Set Plane} {T : Plane → Plane} {ρ : Plane → ℝ}
      {P : Angles → Angles} {q : Angles → ℂ}, HolPatch S T ρ P q →
      (∀ t : ℝ, ∀ y ∈ closedBall (center H I t) (d/2), RotationSeries.Patch P q y M) →
      (∀ t : ℝ, ‖P (center H I t) - center H I (t+Ω)‖ ≤ δ) →
      Trial P X q H I Ω γ M (7*σ) (d/2) ε := by
  let w := 32*σ
  have ax (z : ℂ) (hz : |z.im| < w) := hol z (hz.trans_le (ws.trans (half_le_self ps.le)))
  have real (t : ℝ) : RealPair (X t) := by simp [re,center,RealPair,embedPoint]
  have near (z : ℂ) (hz : |z.im| < w) : ‖X z-center H I z.re‖ ≤ d/2 := by
    rw [← re]
    exact (strip_vertical (fun u hu => (hol u hu).1.differentiableAt)
      (fun u hu => (hol u hu).2) (hz.trans_le (ws.trans (half_le_self ps.le)))).trans
      ((mul_le_mul_of_nonneg_left hz.le pa.le).trans sd)
  have slope (z : ℂ) (hz : |z.im| < w) :
      ‖deriv X z - embedPoint (deriv H z.re,deriv I z.re)‖ ≤ d/2 := by
    have an (t : ℝ) := (hol t (by simp [ps])).1
    have tr : traceReal X = fun u => (H u,I u) := by funext u; simp [traceReal,re,center,embedPoint]
    have der := trace_regular (fun t => (an t).differentiableAt) an per
    have dy := (der.1.differentiable (by norm_num) z.re).hasDerivAt
    rw [der.2.2 z.re,tr] at dy
    have dh : HasDerivAt H (deriv X z.re).1.re z.re := dy.fst
    have di : HasDerivAt I (deriv X z.re).2.re z.re := dy.snd
    rw [dh.deriv,di.deriv,← (real_tangent real z.re (an z.re).differentiableAt).embed]
    have bnd (u : ℂ) (hu : |u.im| < w) : ‖deriv (deriv X) u‖ ≤ A/(s/2) :=
      strip_deriv (half_pos ps) (fun v hv => (hol v hv).1.deriv.differentiableAt)
        (fun v hv => (hol v hv).2) (by rw [sub_half]; exact hu.trans_le ws)
    exact (strip_vertical (fun u hu => (ax u hu).1.deriv.differentiableAt)
      bnd hz).trans ((mul_le_mul_of_nonneg_left hz.le (by positivity)).trans sd')
  have ww : 7*σ ≤ w := by unfold w; linarith
  obtain ⟨δ,pδ,go⟩ := strip_small pw
    (show 0 < (M*A+A)*w + d by unfold w; positivity)
    (show 0 < γ*ε/(2*M^4) by positivity)
  refine ⟨min δ d,lt_min pδ pd,?_⟩
  intro S T ρ P q h patch small
  have atX (z : ℂ) (hz : |z.im| < w) : RotationSeries.Patch P q (X z) M :=
    patch z.re _ (by rw [mem_closedBall,dist_eq_norm]; exact near z hz)
  let R := RotationSeries.residual P X Ω
  have dr (z : ℂ) (hz : |z.im| < w) : HasDerivAt R
      (fderiv ℂ P (X z) (deriv X z) - deriv X (z+Ω)) z := by
    have dz : HasDerivAt (fun t => X (t+Ω)) (deriv X (z+Ω)) z := by
      have dy := (ax (z+Ω) (by simpa using hz)).1.differentiableAt.hasDerivAt
      simpa using! dy.scomp z ((hasDerivAt_id' z).add_const (Ω:ℂ))
    exact ((atX z hz).dp.hasFDerivAt.comp_hasDerivAt z
      (ax z hz).1.differentiableAt.hasDerivAt).sub dz
  have db (z : ℂ) (hz : |z.im| < w) : ‖deriv R z‖ ≤ M*A + A := by
    rw [(dr z hz).deriv]
    refine (norm_sub_le _ _).trans (add_le_add ?_ (ax (z+Ω) (by simpa using hz)).2)
    exact ((fderiv ℂ P (X z)).le_opNorm _).trans
      (mul_le_mul (atX z hz).ret (ax z hz).2 (norm_nonneg _) pm.le)
  have rr (t : ℝ) : ‖R t‖ ≤ min δ d := by
    rw [show R t = P (X t) - X (t+(Ω:ℂ)) from rfl,← Complex.ofReal_add,re,re]
    exact small t
  have hd (z : ℂ) (hz : |z.im| < w) := (dr z hz).differentiableAt
  have bd (z : ℂ) (hz : |z.im| < w) : ‖R z‖ ≤ (M*A+A)*w + d := by
    refine (norm_le_norm_sub_add (R z) (R z.re)).trans
      (add_le_add ?_ ((rr z.re).trans (min_le_right _ _)))
    exact (strip_vertical hd db hz).trans (mul_le_mul_of_nonneg_left hz.le (by positivity))
  exact ⟨fun z hz => (ax z (hz.trans_le ww)).1.differentiableAt,real,⟨per,h.ret,h.den⟩,
    fun z hz => near z (hz.trans_le ww),fun z hz => slope z (hz.trans_le ww),
    go R hd bd (fun t => (rr t).trans (min_le_left _ _))⟩

end Persist
end PlasmaLean.Circular.Construction.Flow
