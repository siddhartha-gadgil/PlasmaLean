/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import TauCeti.Analysis.Complex.Conformal.Jordan.Schoenflies
public import TauCeti.Topology.Homotopy.Isotopy.Alexander
public import TauCeti.LowDimTopology.SolidTorusNeighborhood.Basic

public import PlasmaLean.Design.CircularMovingGraphSolidChain

/-! # Gluing meridians over a closed angular interval -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow
open Set Filter Topology Fields MeasureTheory Real
open scoped Interval
open PolynomialField Vacuum Design.RationalStellarator Real Rotation
open Harmonic Axis Control Forms Contract CircleEquation
open PlasmaLean.Circular.CoilControl.Newton

namespace Persist.GraphMetric
open Metric PhaseData CoilControl CoilControl.SmoothBoundary
open Fields.QSRank
open scoped RealInnerProductSpace ContDiff
open CurvedFace Frequency
namespace Solid

variable {R z S w : ℝ → ℝ → ℝ} {a t u : ℝ} {x y : ℂ}

/-- One turn of the azimuth, retaining both endpoints. -/
abbrev Turn := Icc (0:ℝ) (2*π)

/-- Closed unit meridian disk in the same convention as Tau Ceti. -/
abbrev Disk := closedBall (0:ℂ) 1

/-- Cover the circle by a full closed turn. -/
theorem angle_surjective : Function.Surjective (fun t : Turn => Circle.exp t) := by
  intro y
  obtain ⟨u,rfl⟩ := Circle.exp_surjective y
  obtain ⟨k,hk,_⟩ := existsUnique_sub_zsmul_mem_Ico two_pi_pos u 0
  rw [zero_add] at hk
  refine ⟨⟨_,Ico_subset_Icc_self hk⟩,Circle.exp_eq_exp.mpr ⟨-k,?_⟩⟩
  simp [zsmul_eq_mul,sub_eq_add_neg]

/-- Within the closed turn only its endpoints give two different representatives. -/
theorem angle_eq {t u : Turn} (h : Circle.exp t = Circle.exp u) :
    (t:ℝ) = u ∨ ((t:ℝ) = 0 ∧ (u:ℝ) = 2*π) ∨ ((t:ℝ) = 2*π ∧ (u:ℝ) = 0) := by
  obtain ⟨k,hk⟩ := Circle.exp_eq_exp.mp h
  rcases lt_trichotomy k 0 with hn|rfl|hp
  · have q : (k:ℝ) ≤ -1 := by exact_mod_cast (show k ≤ -1 by omega)
    have w := mul_le_mul_of_nonneg_right q two_pi_pos.le
    exact .inr (.inl ⟨by linarith [u.property.2,t.property.1],
      by linarith [u.property.2,t.property.1]⟩)
  · left
    simpa using hk
  have q : 1 ≤ (k:ℝ) := by exact_mod_cast (show 1 ≤ k by omega)
  have w := mul_le_mul_of_nonneg_right q two_pi_pos.le
  exact .inr (.inr ⟨by linarith [t.property.2,u.property.1],
    by linarith [t.property.2,u.property.1]⟩)

/-- A single choice of angular labels. Only composites agreeing at both endpoints
will be asserted continuous. -/
def label (z : Circle) : Turn := (angle_surjective z).choose

/-- Recover the original angle as a point of the circle. -/
theorem exp_label (z : Circle) : Circle.exp (label z) = z := (angle_surjective z).choose_spec

/-- An initial plane homeomorphism with the full prescribed boundary parametrization. -/
theorem disk0 (e : EmbeddedTorus R z) :
    ∃ A : ℂ ≃ₜ ℂ, ∀ a, A (Circle.exp a) = sectionAt R z (a,0) := by
  let f : Circle → ℂ := fun z₀ => sectionAt R z (label z₀,0)
  have rep (a : ℝ) : f (Circle.exp a) = sectionAt R z (a,0) := by
    obtain ⟨m,hm⟩ := Circle.exp_eq_exp.mp (exp_label (Circle.exp a))
    unfold f
    rw [hm]
    exact ((periodic e 0).int_mul m) a
  have h : IsQuotientMap (fun t : Turn => Circle.exp t) :=
    IsQuotientMap.of_surjective_continuous angle_surjective (by fun_prop)
  have c : Continuous f := by
    apply h.continuous_iff.mpr
    simp only [Function.comp_def,rep]
    exact (section_smooth e).continuous.comp (continuous_subtypeVal.prodMk continuous_const)
  have inj : Function.Injective f := by
    intro x y
    obtain ⟨a,rfl⟩ := Circle.exp_surjective x
    obtain ⟨b,rfl⟩ := Circle.exp_surjective y
    rw [rep,rep]
    intro he
    exact (Circle.exp_eq_exp.mpr (short_eq e he)).symm
  let g := Equiv.ofInjective f inj
  let φ : sphere (0:ℂ) 1 ≃ₜ range f :=
    Continuous.homeoOfEquivCompactToT2 (f := g) (c.subtype_mk fun t => mem_range_self t)
  obtain ⟨A,ha,_⟩ := φ.exists_homeomorph_sphere_eq
  exact ⟨A,fun a => (ha (Circle.exp a)).trans (rep a)⟩

end Solid
end Persist.GraphMetric
end PlasmaLean.Circular.Construction.Flow
