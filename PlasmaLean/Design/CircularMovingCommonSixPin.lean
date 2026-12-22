/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingCommonSixBand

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


open CoilControl

theorem pinnedCost_pos {M K w γ N : ℝ} (pw : 0 < w) (pn : 0 ≤ N) :
    0 < pinnedCost M K w γ N :=
  mul_pos (by positivity) (restartCost_pos _ _ _ (by positivity))

theorem CommonSix.pinned {T : Plane → Plane} {f : ℝ → ℝ} {H : ℝ ≃o ℝ}
    {Ω σ c r γ M K w N : ℝ}
    (prep : CommonSix T H (f ∘ H) Ω γ M K w) (high : ∀ t, |deriv (f ∘ H) t| ≤ N)
    (af : AnalyticOnNhd ℝ f univ) (pf : Function.Periodic f (2*π))
    (ah : AnalyticOnNhd ℝ (fun t => H t) univ) (dh : ∀ t, H (t+2*π) = H t+2*π)
    (low : ∀ t, deriv (fun u => H u) t ∈ Icc (1/4:ℝ) 3)
    (pc : 0 < c) (pr : 0 < r)
    (dt : ∀ q ∈ band f r, DifferentiableAt ℝ T q)
    (tw : ∀ q ∈ band f r, c < σ * deriv (fun u => (T (q.1,u)).1) q.2)
    (freq : Ω/(2*π) ∈ retained γ 6) :
    let b := w/3
    let D := pinnedCost M K w γ N
    ∃ δ : ℝ, 0 < δ ∧ ∃ Y, PinnedStrip T H f Ω γ r b D δ Y ∧
      ∀ ω : ℝ, |ω-Ω| < δ ∧ ω/(2*π) ∈ retained γ 6 →
        ∀ z : ℂ, |z.im| < b → ‖deriv (Y ω) z‖ ≤ 4+N := by
  intro b D
  have pg := prep.2.2.1
  have pw := prep.2.2.2.1
  have pb : 0 < b := by unfold b; positivity
  have pD : 0 < D := pinnedCost_pos pw ((abs_nonneg _).trans (high 0))
  have zero : LiftCurve T H (f ∘ H) Ω 0 (fun t => (H t,f (H t))) := by
    obtain ⟨_,_,_,_,P,q,X,_,_,_,_,agree,re,_,_,_,tr,_⟩ := prep
    have rot (z : ℂ) (hz : |z.im| < w) : P (X z) = X (z+Ω) := by
      apply sub_eq_zero.mp
      exact norm_le_zero_iff.mp (by simpa [RotationSeries.residual] using tr.small z hz)
    have ai : AnalyticOnNhd ℝ (f ∘ H) univ := fun t _ => (af _ trivial).comp (ah t trivial)
    have l := real_lift agree low ai (fun t => by simp [dh,pf (H t)]) pw
      (by norm_num : (0:ℝ) ≤ 1/8) tr (tr.close_zero pw re) rot
    rw [show traceReal X = (fun t => (H t,f (H t))) by
      funext t; simp [traceReal,re,center,embedPoint] ] at l
    exact l
  obtain ⟨ε,δ,_,pd,Y,s,l,bd⟩ := prep.banded high af pf ah dh low pc pr dt tw
  let U := {ω : ℝ | |ω-Ω| < δ ∧ ω/(2*π) ∈ retained γ 6}
  have m : Ω ∈ U := ⟨by simpa using pd,freq⟩
  obtain ⟨v,eq⟩ := (l Ω m).1.1.unique_shift zero (retained_irrational pg freq)
    pc dt tw (l Ω m).2.2.2 (fun t => by simp [band,pr])
  let a := fun ω => s ω - H.symm 0
  let Z := fun ω (z : ℂ) => Y ω (z + a ω)
  have e (ω t) : traceReal (Z ω) t = traceReal (Y ω) (t+a ω) := by simp [traceReal,Z]
  have init (t) : traceReal (Z Ω) t = (H t,f (H t)) := by
    have hv := (l Ω m).2.1
    rw [eq] at hv
    have e₀ : s Ω+v = H.symm 0 := H.injective (by rw [H.apply_symm_apply]; exact hv)
    rw [e,eq,show t+a Ω+v = t by unfold a; linarith]
  have lip (ω) (x : ω ∈ U) (ν) (y : ν ∈ U) (z : ℂ) (hz : |z.im| < b) :
      ‖Z ν z-Z ω z‖ ≤ D*|ν-ω| := by
    have q := bd ω x ν y (z-H.symm 0) (by simpa using hz)
    unfold Z a
    simp only [Complex.ofReal_sub,← add_sub_assoc]
    convert q using 4 <;> ring
  have cx : ∀ z : ℂ, |z.im| < b → DifferentiableAt ℂ (Z Ω) z :=
    fun z h => ((l Ω m).1.2.2 (z+a Ω) (by simpa using h)).comp z (by fun_prop)
  refine ⟨δ,pd,Z,⟨init,?_,lip⟩,?_⟩
  case refine_2 =>
    intro ω m z hz
    unfold Z
    rw [deriv_comp_add_const]
    exact (l ω m).2.2.1 _ (by simpa using hz)
  intro ω x
  refine ⟨?_,?_,fun t => by rw [e]; exact (l ω x).2.2.2 _⟩
  · rw [show (D + D/(b/2))*|ω-Ω| = D*|ω-Ω| + (D*|ω-Ω|)/(b/2) by ring]
    exact shifted_strip (l ω x).1 pb (by positivity) cx init (a ω) (lip Ω m ω x)
  · rw [e,show H.symm 0 + a ω = s ω by unfold a; ring]
    exact (l ω x).2.1

end Persist
end PlasmaLean.Circular.Construction.Flow
