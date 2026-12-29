/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphSolidLipschitz

/-! # A continuous McShane extension of the short meridian displacement -/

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

/-- Scalar extension. The minimum is taken over one fixed label interval. -/
def envelope (R z : ℝ → ℝ → ℝ) (p : ℂ → ℝ) (t s : ℝ) (x : ℂ) : ℝ :=
  sInf ((fun a => p (step R z t s a) + ‖x - sectionAt R z (a,t)‖/4) '' Icc 0 (2*π))

/-- The displacement is continuous in position, base azimuth and step. -/
theorem envelope_cont (e : EmbeddedTorus R z) {p : ℂ → ℝ} (c : Continuous p) :
    Continuous (fun y : Plane × ℂ => envelope R z p y.1.1 y.1.2 y.2) := by
  let F := fun (y : Plane × ℂ) a =>
    p (step R z y.1.1 y.1.2 a) + ‖y.2 - sectionAt R z (a,y.1.1)‖/4
  have cs := (section_smooth e).continuous
  exact isCompact_Icc.continuous_sInf (f := F)
    (show Continuous (fun q : (Plane × ℂ) × ℝ => F q.1 q.2) by unfold F step; fun_prop)

/-- Evaluating at a minimizer for the other point gives the one-sided bound. -/
theorem envelope_le (e : EmbeddedTorus R z) {p : ℂ → ℝ} (c : Continuous p)
    (t s : ℝ) (x y : ℂ) :
    envelope R z p t s x ≤ envelope R z p t s y + ‖x-y‖/4 := by
  let F := fun w a => p (step R z t s a) + ‖w - sectionAt R z (a,t)‖/4
  have cs := (section_smooth e).continuous
  have h (w : ℂ) : Continuous (F w) := by unfold F step; fun_prop
  obtain ⟨b,hb,he⟩ := isCompact_Icc.exists_sInf_image_eq
    (nonempty_Icc.mpr two_pi_pos.le) (h y).continuousOn
  unfold envelope
  rw [he]
  refine (csInf_le (isCompact_Icc.image (h x)).bddBelow (mem_image_of_mem _ hb)).trans ?_
  have tr := norm_add_le (x-y) (y-sectionAt R z (b,t))
  simp only [sub_add_sub_cancel] at tr
  unfold F
  linarith only [tr]

/-- The extension has constant at most one quarter. -/
theorem envelope_bound (e : EmbeddedTorus R z) {p : ℂ → ℝ} (c : Continuous p)
    (t s : ℝ) (x y : ℂ) :
    |envelope R z p t s x - envelope R z p t s y| ≤ ‖x-y‖/4 := by
  have r := envelope_le e c t s y x
  rw [norm_sub_rev] at r
  exact abs_le.mpr ⟨by linarith only [r],by linarith only [envelope_le e c t s x y]⟩

/-- A displacement estimate on one meridian. -/
def Short (R z : ℝ → ℝ → ℝ) (t s : ℝ) : Prop :=
  ∀ a ∈ Icc 0 (2*π), ∀ b ∈ Icc 0 (2*π), ‖step R z t s a - step R z t s b‖ ≤
    ‖sectionAt R z (a,t) - sectionAt R z (b,t)‖/4

/-- On the labelled boundary the extension has the exact prescribed value. -/
theorem Short.envelope_eq {s : ℝ} (h : Short R z t s) (e : EmbeddedTorus R z)
    {p : ℂ → ℝ} (c : ∀ x y, |p x - p y| ≤ ‖x-y‖) (a : ℝ) :
    envelope R z p t s (sectionAt R z (a,t)) = p (step R z t s a) := by
  obtain ⟨k,hk,_⟩ := existsUnique_sub_zsmul_mem_Ico two_pi_pos a 0
  rw [zero_add] at hk
  let b := a - k • (2*π)
  have hb : b ∈ Icc 0 (2*π) := Ico_subset_Icc_self hk
  have w (t : ℝ) : sectionAt R z (b,t) = sectionAt R z (a,t) :=
    ((periodic e t).zsmul k).sub_eq _
  have d : step R z t s b = step R z t s a := by rw [step,w,w]; rfl
  unfold envelope
  apply IsLeast.csInf_eq
  constructor
  · exact ⟨b,hb,by simp [w,d]⟩
  rintro _ ⟨u,hu,rfl⟩
  have l := (abs_le.mp ((c _ _).trans (h b hb u hu))).2
  rw [w,d] at l
  linarith only [l]

end Solid
end Persist.GraphMetric
end PlasmaLean.Circular.Construction.Flow
