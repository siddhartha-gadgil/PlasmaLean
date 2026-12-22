/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingStrip

/-! # Phase normalization of nearby tori on a common strip -/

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


def PinnedStrip (T : Plane → Plane) (H : ℝ ≃o ℝ) (f : ℝ → ℝ) (Ω γ r b D δ : ℝ)
    (Y : ℝ → ℂ → Angles) :=
  let U := {ω : ℝ | |ω-Ω| < δ ∧ ω/(2*π) ∈ retained γ 6}
  (∀ t, traceReal (Y Ω) t = (H t,f (H t))) ∧
  (∀ ω ∈ U, StripLift T H (f ∘ H) ω ((D + D/(b/2))*|ω-Ω|) b (Y ω) ∧
    (traceReal (Y ω) (H.symm 0)).1 = 0 ∧ ∀ t, traceReal (Y ω) t ∈ band f r) ∧
  ∀ ω ∈ U, ∀ ν ∈ U, ∀ z : ℂ, |z.im| < b → ‖Y ν z - Y ω z‖ ≤ D*|ν-ω|

theorem pinned_strip {T : Plane → Plane} {ρ : Plane → ℝ} {f : ℝ → ℝ} {H : ℝ ≃o ℝ}
    {Ω σ c r γ : ℝ} (af : AnalyticOnNhd ℝ f univ) (pf : Function.Periodic f (2*π))
    (ah : AnalyticOnNhd ℝ (fun t => H t) univ) (dh : ∀ t, H (t+2*π) = H t+2*π)
    (low : ∀ t, deriv (fun u => H u) t ∈ Icc (1/4:ℝ) 3)
    (pc : 0 < c) (pr : 0 < r)
    (dt : ∀ q ∈ band f r, DifferentiableAt ℝ T q)
    (tw : ∀ q ∈ band f r, c < σ * deriv (fun u => (T (q.1,u)).1) q.2)
    (prep : PreparedGraph (band f r) T ρ H (f ∘ H) Ω)
    (hit : IntersectionData T H (f ∘ H))
    (pg : 0 < γ) (freq : Ω/(2*π) ∈ retained γ 6)
    (zero : LiftCurve T H (f ∘ H) Ω 0 (fun t => (H t,f (H t)))) :
    ∃ b D δ : ℝ, 0 < b ∧ 0 < D ∧ 0 < δ ∧ ∃ Y, PinnedStrip T H f Ω γ r b D δ Y := by
  obtain ⟨b,D,ε,δ,pb,pD,_,pd,Y,s,l,bd⟩ := banded_strip af pf ah dh low pc pr dt tw prep hit pg
  let U := {ω : ℝ | |ω-Ω| < δ ∧ ω/(2*π) ∈ retained γ 6}
  have m : Ω ∈ U := ⟨by simpa using pd,freq⟩
  obtain ⟨v,eq⟩ := (l Ω m).1.1.unique_shift zero (retained_irrational pg freq)
    pc dt tw (l Ω m).2.2 (fun t => by simp [band,pr])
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
  refine ⟨b,D,δ,pb,pD,pd,Z,init,?_,lip⟩
  intro ω x
  refine ⟨?_,?_,fun t => by rw [e]; exact (l ω x).2.2 _⟩
  · rw [show (D + D/(b/2))*|ω-Ω| = D*|ω-Ω| + (D*|ω-Ω|)/(b/2) by ring]
    exact shifted_strip (l ω x).1 pb (by positivity) cx init (a ω) (lip Ω m ω x)
  · rw [e,show H.symm 0 + a ω = s ω by unfold a; ring]
    exact (l ω x).2.1

end Persist
end PlasmaLean.Circular.Construction.Flow
