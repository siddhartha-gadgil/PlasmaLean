/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphWallFiniteGapWindow

/-! # Uniform bounds on the vacuum form from the unit sphere -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow
open Set Filter Topology Fields MeasureTheory Real
open PolynomialField Vacuum Design.RationalStellarator Real Rotation
open Harmonic Axis Control Forms Contract CircleEquation
open PlasmaLean.Circular.CoilControl.Newton

namespace Persist
open Metric

open PhaseData
open CoilControl CoilControl.SmoothBoundary
open Fields.QSRank
open scoped RealInnerProductSpace
namespace GraphMetric

open CurvedFace Frequency
open scoped ContDiff

namespace WallPath
namespace Nonlinear

namespace Gap

open Material WallVacuum

variable {D W : Set Space} {B Y V X Z : Space → Space}
    {R : ℝ → Space ≃ₜ Space} {t s : ℝ} {x : Space} {I : Set ℝ}

variable {a b : Space} {L r m : ℝ}

private theorem normalized (a : Space) (h : a ≠ 0) :
    ‖a‖⁻¹ • a ∈ sphere (0:Space) 1 := by
  simp [norm_smul,h]

theorem lower (cp : IsCompact (closure D)) (k : IsCompact I)
    (c : ContDiff ℝ 2 (fun z : ℝ × Space => R z.1 z.2))
    (p : Positive R I D) :
    ∃ m > (0:ℝ), ∀ s ∈ I, ∀ x ∈ closure D, ∀ a, m*‖a‖^2 ≤ form R s x a a := by
  let A := sphere (0:Space) 1
  have u : ∃ m > (0:ℝ), ∀ s ∈ I, ∀ x ∈ closure D, ∀ a ∈ A, m ≤ form R s x a a := by
    have r := (form_cont c p A).inv₀ (fun z h => (form_pos (p _ h.1.1 _ h.1.2) h.2).ne')
    obtain ⟨M,b⟩ := ((k.prod cp).prod (isCompact_sphere ..)).exists_bound_of_continuousOn r
    refine ⟨(|M|+1)⁻¹,by positivity,?_⟩
    intro s hs x hx a ha
    have pos := form_pos (p s hs x hx) ha
    have v := b ((s,x),a) ⟨⟨hs,hx⟩,ha⟩
    change ‖(form R s x a a)⁻¹‖ ≤ M at v
    rw [Real.norm_of_nonneg (inv_nonneg.mpr pos.le)] at v
    have z := v.trans ((le_abs_self M).trans (le_add_of_nonneg_right zero_le_one))
    simpa only [one_div,inv_inv] using one_div_le_one_div_of_le (inv_pos.mpr pos) z
  obtain ⟨m,a,h⟩ := u
  refine ⟨m,a,?_⟩
  intro s hs x hx b
  by_cases t : b = 0
  · simp [t,form]
  have e := h s hs x hx _ (normalized b t)
  rw [form_scale,← mul_inv,← sq,← div_eq_inv_mul] at e
  exact (le_div_iff₀ (pow_pos (norm_pos_iff.mpr t) _)).mp e

def Bounded (R : ℝ → Space ≃ₜ Space) (I : Set ℝ) (D : Set Space) (L : ℝ) :=
  ∀ s ∈ I, ∀ x ∈ closure D, ∀ a b, ‖rate R s x a b‖ ≤ L*(‖a‖*‖b‖)

theorem upper (cp : IsCompact (closure D)) (k : IsCompact I)
    (c : ContDiff ℝ 2 (fun z : ℝ × Space => R z.1 z.2))
    (p : Positive R I D) : ∃ L ≥ (0:ℝ), Bounded R I D L := by
  have a := isCompact_sphere (0:Space) 1
  obtain ⟨L,u⟩ := ((k.prod cp).prod (a.prod a)).exists_bound_of_continuousOn (rate_cont c p _)
  refine ⟨|L|,abs_nonneg _,?_⟩
  intro s hs x hx v w
  by_cases tv : v = 0
  · simp [tv,rate]
  by_cases tw : w = 0
  · simp [tw,rate]
  have h := (u ((s,x),‖v‖⁻¹ • v,‖w‖⁻¹ • w)
    ⟨⟨hs,hx⟩,normalized v tv,normalized w tw⟩).trans (le_abs_self _)
  have n := norm_pos_iff.mpr tv
  have m := norm_pos_iff.mpr tw
  dsimp only at h
  rw [rate_scale,← mul_inv,← div_eq_inv_mul,norm_div,
    Real.norm_of_nonneg (mul_nonneg n.le m.le)] at h
  exact (div_le_iff₀ (mul_pos n m)).mp h

end Gap
end Nonlinear
end WallPath
end GraphMetric
end Persist
end PlasmaLean.Circular.Construction.Flow
