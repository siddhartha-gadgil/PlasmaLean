/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingCommonSixTube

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


private theorem vertical_bound {X : ℂ → Angles} {s A : ℝ}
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

theorem common_trial {S : Set Plane} {T : Plane → Plane} {ρ : Plane → ℝ}
    {P : Angles → Angles} {q : Angles → ℂ} {X : ℂ → Angles} {H I : ℝ → ℝ}
    {Ω γ M d s A w : ℝ}
    (h : HolPatch S T ρ P q) (rot : ∀ t, T (H t,I t) = (H (t+Ω),I (t+Ω)))
    (re : ∀ t : ℝ, X t = center H I t) (per : ∀ z, X (z+2*π) = X z + ((2*π,0):Angles))
    (ps : 0 < s) (pa : 0 ≤ A)
    (hol : ∀ z : ℂ, |z.im| < s → AnalyticAt ℂ X z ∧ ‖deriv X z‖ ≤ A)
    (pw : 0 < w) (ws : w ≤ s/2) (sd : A*w ≤ d/2) (sd' : A/(s/2)*w ≤ d/2)
    (dp : ∀ t : ℝ, ∀ y ∈ closedBall (center H I t) (d/2), DifferentiableAt ℂ P y) :
    Trial P X q H I Ω γ M w (d/2) 0 ∧
      ∀ ω u : ℝ, ‖center H I (u+ω) - center H I (u+Ω)‖ ≤ A*|ω-Ω| := by
  have ax (z : ℂ) (hz : |z.im| < w) := hol z (hz.trans_le (ws.trans (half_le_self ps.le)))
  have real (t : ℝ) : RealPair (X t) := by simp [re,center,RealPair,embedPoint]
  have near (z : ℂ) (hz : |z.im| < w) : ‖X z-center H I z.re‖ ≤ d/2 := by
    rw [← re]
    exact (vertical_bound (fun u hu => (hol u hu).1.differentiableAt)
      (fun u hu => (hol u hu).2) (hz.trans_le (ws.trans (half_le_self ps.le)))).trans
      ((mul_le_mul_of_nonneg_left hz.le pa).trans sd)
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
    exact (vertical_bound (fun u hu => (ax u hu).1.deriv.differentiableAt)
      bnd hz).trans ((mul_le_mul_of_nonneg_left hz.le (by positivity)).trans sd')
  have step (t : ℝ) : P (X t) = X (t+(Ω:ℂ)) := by
    rw [← Complex.ofReal_add,re,re,center,center,h.agree,rot]
  have eq (z : ℂ) (hz : |z.im| < w) : P (X z) = X (z+Ω) := by
    have l (t : ℂ) (ht : |t.im| < w) : DifferentiableAt ℂ (P ∘ X) t :=
      (dp t.re _ (by rw [mem_closedBall,dist_eq_norm]; exact near t ht)).comp t
        (ax t ht).1.differentiableAt
    have r (t : ℂ) (ht : |t.im| < w) : DifferentiableAt ℂ (fun t => X (t+Ω)) t :=
      (ax (t+Ω) (by simpa using ht)).1.differentiableAt.comp t (by fun_prop)
    exact Prod.ext
      (line_identity (f := fun u => (P (X u)).1) (g := fun u => (X (u+Ω)).1)
        (fun u hu => (l u hu).fst) (fun u hu => (r u hu).fst)
        (fun t => congrArg Prod.fst (step t)) hz)
      (line_identity (f := fun u => (P (X u)).2) (g := fun u => (X (u+Ω)).2)
        (fun u hu => (l u hu).snd) (fun u hu => (r u hu).snd)
        (fun t => congrArg Prod.snd (step t)) hz)
  refine ⟨⟨fun z hz => (ax z hz).1.differentiableAt,real,⟨per,h.ret,h.den⟩,near,slope,
    fun z hz => by simp [RotationSeries.residual,eq z hz]⟩,?_⟩
  intro ω u
  have e := residual_bound ax eq ω u (by simpa using pw)
  rw [RotationSeries.residual,step,← Complex.ofReal_add,← Complex.ofReal_add,re,re,norm_sub_rev] at e
  exact e

end Persist
end PlasmaLean.Circular.Construction.Flow
