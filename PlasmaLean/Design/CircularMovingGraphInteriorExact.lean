/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphInteriorSolve

/-! # A uniform invariant graph theorem for perturbations of the return map -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow
open Set Filter Topology Fields MeasureTheory Real
open scoped Interval
open PolynomialField Vacuum Design.RationalStellarator Real Rotation
open Harmonic Axis Control Forms Contract CircleEquation
open PlasmaLean.Circular.CoilControl.Newton

open PhaseData Stress Metric Persist

namespace RotationSeries
open Persist.InteriorSeed

variable {H I : ℝ → ℝ} {Ω γ M K J R d w δ L : ℝ}

/-- A fixed analytic strip works for arbitrarily small tolerances and arbitrary
return maps having the same intersection and Newton estimates. -/
theorem exact_for_small_trial (hf : Ω/(2*π) ∈ CoilControl.retained γ 6) (pg : 0 < γ)
    (hm : 1 ≤ M) (pr : 0 < R) (pd : 0 < d) (pw : 0 < w) (pδ : 0 < δ) (pl : 0 ≤ L) :
    ∃ b : ℝ, 0 < b ∧ ∀ η : ℝ, 0 < η → ∃ e : ℝ, 0 < e ∧
      ∀ (T : Plane → Plane) (P : Angles → Angles) (q : Angles → ℂ) (X : ℂ → Angles),
        HitBound T H I δ L → (∀ x, P (embedPoint x) = embedPoint (T x)) →
        (∀ t : ℝ, X t = Persist.center H I t) →
        Trial P X q H I Ω γ M w (d/2) e →
        (∀ Y v E, 0 < v → Trial P Y q H I Ω γ M v d E →
          StepData P Y q Ω v M K γ E J R ∧ Reality P Y q) →
        ∃ Z : ℂ → Angles, Trial P Z q H I Ω γ M b d 0 ∧ CloseGraph Z H I η ∧
          ∀ z : ℂ, |z.im| < b → P (Z z) = Z (z+Ω) ∧ ‖Z z-X z‖ ≤ η := by
  let σ := min (w/12) 1
  have ps : 0 < σ := lt_min (by positivity) one_pos
  have unit : σ ≤ 1 := min_le_right _ _
  have bd := (budget_bounds ps unit).1
  let b := w/2
  have pb : 0 < b := half_pos pw
  have le : b+6*σ ≤ w := by unfold b; linarith [show σ ≤ w/12 from min_le_left _ _]
  refine ⟨b,pb,?_⟩
  intro η pη
  let a := min (min η R) (min δ (d/2))
  have pa : 0 < a := lt_min (lt_min pη pr) (lt_min pδ (half_pos pd))
  have small (x y : ℝ) (py : 0 < y) : ∀ᶠ e : ℝ in 𝓝[>] 0, x*e ≤ y :=
    ((continuous_const.mul continuous_id).continuousWithinAt (s := Ioi (0:ℝ))).eventually
      (ge_mem_nhds (by simpa using py))
  have pos : ∀ᶠ e : ℝ in 𝓝[>] 0, 0 < e := self_mem_nhdsWithin
  obtain ⟨e,pe,err,mv⟩ := (pos.and
    ((small (sixCost M K L J) ((budget σ)^8/2^34) (by positivity)).and
     (small (radiusCost M K) (a*(budget σ)^5/2) (by positivity)))).exists
  refine ⟨e,pe,?_⟩
  intro T P q X hit agree re tr step
  have aη : a ≤ η := min_le_of_left_le (min_le_left _ _)
  have ar : a ≤ R := min_le_of_left_le (min_le_right _ _)
  have ad : a ≤ δ := min_le_of_right_le (min_le_left _ _)
  have ah : a ≤ d/2 := min_le_of_right_le (min_le_right _ _)
  obtain ⟨Z,t,near,exactZ⟩ := solve_six_uniform_fixed hit pl agree hf pg
    ((tr.restrict_width le).weaken (D := d-a) (by linarith)) re step hm
    (show 0 ≤ e from le_of_lt pe) ps unit pb pa ar ad err mv
  exact ⟨Z,t,⟨fun u => (near.1 u).trans aη,fun u => (near.2 u).trans aη⟩,
    fun z hz => ⟨(exactZ z hz).1,(exactZ z hz).2.trans aη⟩⟩

/-- Any family of sufficiently accurate common-width trials gives exact
invariant curves, arbitrarily close in the real C¹ norm and in complex values. -/
theorem exact_eventually {α : Type*} {l : Filter α}
    {T : α → Plane → Plane} {P : α → Angles → Angles} {q : α → Angles → ℂ}
    {X : α → ℂ → Angles}
    (hf : Ω/(2*π) ∈ CoilControl.retained γ 6) (pg : 0 < γ)
    (hm : 1 ≤ M) (pr : 0 < R) (pd : 0 < d) (pw : 0 < w) (pδ : 0 < δ) (pl : 0 ≤ L)
    (hits : ∀ᶠ i in l, HitBound (T i) H I δ L)
    (agree : ∀ᶠ i in l, ∀ x, P i (embedPoint x) = embedPoint (T i x))
    (real : ∀ᶠ i in l, ∀ t : ℝ, X i t = Persist.center H I t)
    (tr : ∀ e : ℝ, 0 < e → ∀ᶠ i in l, Trial (P i) (X i) (q i) H I Ω γ M w (d/2) e)
    (step : ∀ᶠ i in l, ∀ Y v E, 0 < v → Trial (P i) Y (q i) H I Ω γ M v d E →
      StepData (P i) Y (q i) Ω v M K γ E J R ∧ Reality (P i) Y (q i)) :
    ∃ b : ℝ, 0 < b ∧ ∀ η : ℝ, 0 < η → ∀ᶠ i in l, ∃ Z : ℂ → Angles,
      Trial (P i) Z (q i) H I Ω γ M b d 0 ∧ CloseGraph Z H I η ∧
        ∀ z : ℂ, |z.im| < b → P i (Z z) = Z (z+Ω) ∧ ‖Z z-X i z‖ ≤ η := by
  obtain ⟨b,pb,solve⟩ := exact_for_small_trial (H := H) (I := I) (K := K) (J := J)
    hf pg hm pr pd pw pδ pl
  refine ⟨b,pb,?_⟩
  intro η pη
  obtain ⟨e,pe,go⟩ := solve η pη
  filter_upwards [hits,agree,real,tr e pe,step] with i hi ai ri ti si
  exact go (T i) (P i) (q i) (X i) hi ai ri ti si

end RotationSeries
end PlasmaLean.Circular.Construction.Flow
