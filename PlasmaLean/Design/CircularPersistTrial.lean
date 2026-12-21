/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularPersistHolSlope
public import PlasmaLean.Design.CircularPersistHolShift
public import PlasmaLean.Design.CircularPersistHolPatch

/-! # Initializing trial curves on a fixed strip at nearby rotations -/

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

variable {S : Set Plane} {T : Plane → Plane} {ρ : Plane → ℝ}
  {P : Angles → Angles} {q : Angles → ℂ} {Y : ℝ → Plane} {X : ℂ → Angles} {Ω : ℝ}
  {H I : ℝ → ℝ}

def center (H I : ℝ → ℝ) (u : ℝ) := embedPoint (H u,I u)

theorem start_trial (h : HolPatch S T ρ P q)
    (a : AnalyticOnNhd ℝ (fun t => (H t,I t)) univ)
    (deg : ∀ t, (H (t+2*π),I (t+2*π)) = (H t,I t) + ((2*π,0):Plane))
    (ins : ∀ t, (H t,I t) ∈ S) (rot : ∀ t, T (H t,I t) = (H (t+Ω),I (t+Ω))) :
    ∃ X : ℂ → Angles, (∀ t : ℝ, X t = center H I t) ∧
      ∃ C : ℝ, 0 < C ∧ (∀ ω u : ℝ, ‖center H I (u+ω) - center H I (u+Ω)‖ ≤ C*|ω-Ω|) ∧
      ∀ d : ℝ, 0 < d → ∃ w : ℝ, 0 < w ∧
        (∀ z : ℂ, |z.im| < w → AnalyticAt ℂ X z ∧ P (X z) = X (z+Ω)) ∧
        ∀ ω γ M e : ℝ, C*|ω-Ω| ≤ γ*e/(2*M^4) → Trial P X q H I ω γ M w d e := by
  obtain ⟨Z,re,per,ax⟩ := hol_curve a deg
  have ap (t : ℝ) : AnalyticAt ℂ P (Z t) := by rw [re]; exact h.ap _ (ins t)
  have step (t : ℝ) : P (Z t) = Z (t+(Ω:ℂ)) := by
    rw [← Complex.ofReal_add,re,re,h.agree,rot]
  obtain ⟨s,ps,eq⟩ := hol_shift ax ap per h.ret step
  obtain ⟨r,C,pr,pc,bd⟩ := hol_bounds ax per one_pos
  have sr := lt_min ps pr
  have res := residual_bound (X := Z) (d := min s r) (M := C)
    (fun z hz => ⟨(bd z (lt_min_iff.mp hz).2).1,(bd z (lt_min_iff.mp hz).2).2.1⟩)
    (fun z hz => eq z (lt_min_iff.mp hz).1)
  refine ⟨Z,re,C,pc,?_,?_⟩
  · intro ω u
    have e := res ω u (by simpa using sr)
    rw [RotationSeries.residual,step,← Complex.ofReal_add,← Complex.ofReal_add,re,re,
      norm_sub_rev] at e
    exact e
  intro d pd
  obtain ⟨w,_,pw,_,near⟩ := hol_bounds ax per pd
  obtain ⟨b,pb,sl⟩ := hol_slope ax per re pd
  refine ⟨min (min s r) (min w b),lt_min sr (lt_min pw pb),?_,?_⟩
  · intro z hz
    obtain ⟨hs,hr⟩ := lt_min_iff.mp (lt_min_iff.mp hz).1
    exact ⟨(bd z hr).1,eq z hs⟩
  intro ω γ M e small
  refine ⟨fun z hz => (near z (lt_min_iff.mp (lt_min_iff.mp hz).2).1).1.differentiableAt,
    fun t => by simp [re,RealPair,embedPoint],⟨per,h.ret,h.den⟩,?_,
    fun z hz => sl z (lt_min_iff.mp (lt_min_iff.mp hz).2).2,
    fun z hz => (res ω z (lt_min_iff.mp hz).1).trans small⟩
  intro z hz
  have e := (near z (lt_min_iff.mp (lt_min_iff.mp hz).2).1).2.2
  rw [re,dist_eq_norm] at e
  exact e.le

end Persist

end PlasmaLean.Circular.Construction.Flow
