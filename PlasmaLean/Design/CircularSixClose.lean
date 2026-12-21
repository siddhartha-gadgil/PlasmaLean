/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularFrameClose
public import PlasmaLean.Design.CircularPersistIntersection

/-! # Intersection trace for a sufficiently close corrected graph -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.RotationSeries

open Real Set Persist PlasmaLean.Circular.CoilControl.Newton

theorem correction_trace {T : Plane → Plane} {H I : ℝ → ℝ} (h : IntersectionData T H I) :
    ∃ δ L : ℝ, 0 < δ ∧ 0 ≤ L ∧ ∀ P : Angles → Angles,
      (∀ q, P (embedPoint q) = embedPoint (T q)) →
      ∀ {X Y q Ω b σ M K γ e J d}, Correction P X Y q Ω b σ M K γ e J L →
        2*σ < b → CloseGraph Y H I d → d ≤ δ → GraphTrace P Y Ω L := by
  obtain ⟨δ,L,pδ,pL,trace⟩ := h
  refine ⟨δ,L,pδ,pL,?_⟩
  intro P agree X Y q Ω b σ M K γ e J d corr lt near small
  have diff : DifferentiableOn ℂ Y {z : ℂ | |z.im| < b-2*σ} :=
    fun z hz => (corr.hol z hz).differentiableWithinAt
  have an (t : ℝ) : AnalyticAt ℂ Y t := diff.analyticAt
    ((isOpen_lt Complex.continuous_im.abs continuous_const).mem_nhds (by simp; linarith))
  exact trace P Y agree an corr.real corr.periods.curve
    ⟨fun t => (near.1 t).trans small,fun t => (near.2 t).trans small⟩ Ω

end PlasmaLean.Circular.Construction.Flow.RotationSeries
