/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularSixSolve

/-! # Local persistence for retained shifts -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow
open Set Filter Topology Fields MeasureTheory Real
open scoped Interval
open PolynomialField Vacuum Design.RationalStellarator Real Rotation
open Harmonic Axis Control Forms Contract CircleEquation
open PlasmaLean.Circular.CoilControl.Newton

namespace Persist
open Metric

open RotationSeries

def Persists (S : Set Plane) (T : Plane → Plane) (ρ : Plane → ℝ)
    (H I : ℝ → ℝ) (Ω : ℝ) :=
  ∀ γ : ℝ, 0 < γ → ∃ (P : Angles → Angles) (q : Angles → ℂ) (b D : ℝ),
    HolPatch S T ρ P q ∧ 0 < b ∧ 0 < D ∧ ∀ᶠ ω : ℝ in 𝓝 Ω,
      ω/(2*π) ∈ CoilControl.retained γ 6 →
      ∃ Z : ℂ → Angles, (∀ t : ℝ, RealPair (Z t)) ∧ Periods P Z q ∧
        CloseGraph Z H I (D*|ω-Ω|) ∧ ∀ z : ℂ, |z.im| < b →
          DifferentiableAt ℂ Z z ∧ P (Z z) = Z (z+ω)

theorem persists {S : Set Plane} {T : Plane → Plane} {ρ : Plane → ℝ}
    {H I : ℝ → ℝ} {Ω : ℝ}
    (prep : PreparedGraph S T ρ H I Ω) (hit : IntersectionData T H I) :
    Persists S T ρ H I Ω := by
  intro γ pg
  obtain ⟨P,q,X,h,re,init⟩ := prep
  obtain ⟨M,K,J,R,d,w,C,hm,pr,pd,_,pw,pc,hol,start,uniform⟩ := init γ pg
  obtain ⟨δ,L,pδ,_,solve⟩ := solve_six hit
  let σ := min (w/12) 1
  have ps : 0 < σ := by unfold σ; positivity
  have unit : σ ≤ 1 := min_le_right _ _
  have bd : 0 < RotationSeries.budget σ := (budget_bounds ps unit).1
  let b := w/2
  have pb : 0 < b := half_pos pw
  have le : b+6*σ ≤ w := by unfold b; linarith [show σ ≤ w/12 from min_le_left _ _]
  let D := (|radiusCost M K * C| + 1)*2/(RotationSeries.budget σ)^5
  have pD : 0 < D := by unfold D; positivity
  refine ⟨P,q,b,D,h,pb,pD,?_⟩
  have small (A B : ℝ) (p : 0 < B) : ∀ᶠ ω : ℝ in 𝓝 Ω, A*|ω-Ω| < B := by
    have f : Continuous (fun ω : ℝ => A*|ω-Ω|) := by fun_prop
    exact f.continuousAt.eventually (gt_mem_nhds (by simp [p]))
  filter_upwards [small C d pd,small D (d/2) (half_pos pd),small D R pr,small D δ pδ,
    small (sixCost M K L J*C) ((RotationSeries.budget σ)^8/2^34) (by positivity)] with ω oc od or' oδ oe
  intro hf
  have x := start ω _ le_rfl
  by_cases eq : ω = Ω
  · subst ω
    refine ⟨X,x.real,x.periods,?_,fun z hz => ⟨x.hol z (by linarith),(hol z (by linarith)).2⟩⟩
    simpa using x.close_zero pw re
  have po := abs_pos.mpr (sub_ne_zero.mpr eq)
  have first := (x.restrict_width le).weaken (D := d-D*|ω-Ω|) (by linarith)
  have mv : radiusCost M K * (C*|ω-Ω|) ≤ D*|ω-Ω| *(RotationSeries.budget σ)^5/2 := by
    rw [← mul_assoc]
    refine le_trans (mul_le_mul_of_nonneg_right
      ((le_abs_self _).trans (le_add_of_nonneg_right zero_le_one)) po.le) ?_
    exact le_of_eq (by unfold D; field_simp)
  obtain ⟨Z,y,near,rot⟩ := solve h.agree hf pg first re
    (fun Y v E pv => uniform Y ω v E pv oc.le) hm (by positivity) ps unit pb
    (by positivity) or'.le oδ.le (by rw [← mul_assoc]; exact oe.le) mv
  exact ⟨Z,y.real,y.periods,near,fun z hz => ⟨y.hol z hz,rot z hz⟩⟩

end Persist

end PlasmaLean.Circular.Construction.Flow
