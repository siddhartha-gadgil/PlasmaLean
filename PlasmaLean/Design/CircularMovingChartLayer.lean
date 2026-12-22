/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGradientLayer
public import PlasmaLean.Design.CircularMeridianDescent

/-! # The incident layer after removing its linked circulation -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow
open Set Filter Topology Fields MeasureTheory Real
open scoped Interval
open PolynomialField Vacuum Design.RationalStellarator Real Rotation
open Harmonic Axis Control Forms Contract CircleEquation
open PlasmaLean.Circular.CoilControl.Newton

namespace Persist.CurvedFace

variable (i : CurvedFace)

open CoilControl
open scoped RealInnerProductSpace

open PhaseData

open SmoothBoundary

open CoilControl

theorem chart_layer (o : CurvedFace) (out : o.Outward (core o.R o.z))
    (cp : IsCompact (closure (core o.R o.z))) (solve : NeumannSolvable o)
    {Ω : Set Space} {H : Space → Space} {Φ : ℝ × ℝ × ℝ → Space} {δ : ℝ}
    (chart : SolidChart Φ δ) (pd : 0 < δ)
    (mem : ∀ p ∈ tubeParams δ, Φ p ∈ Ω ∩ (range CoilControl.link)ᶜ)
    (sub : closure (core o.R o.z) ⊆ Φ '' tubeParams δ) (vac : VacuumField Ω H)
    {K : Set Space} (inc : K ⊆ core o.R o.z) {μ : ℝ} (pm : 0 < μ) :
    let I := axisPeriod H / axisPeriod (linkField μ 1)
    ∃ (F : ↥angularCell → Frame K) (c : ↥angularCell → ℝ),
      Continuous (fun q => (F q).centre) ∧ Continuous (fun q => (F q).u) ∧
      Continuous (fun q => (F q).v) ∧ Continuous c ∧
      EqOn H (fun y => I • filamentField μ 1 CoilControl.link 0 (2*π) y +
        ∫ q, c q • dipole μ (F q).centre (F q).u (F q).v y ∂squareMeasure)
        (core o.R o.z) := by
  intro I
  let D := Φ '' tubeParams δ
  have op : IsOpen D := by
    apply isOpen_iff_mem_nhds.mpr
    rintro _ ⟨p,hp,rfl⟩
    obtain ⟨u,eq,du,right⟩ := chart_lift chart.smooth p (chart.regular p hp)
    filter_upwards [right,du.continuousAt.eventually
      ((tube_open δ).eventually_mem (show u (Φ p) ∈ tubeParams δ by rwa [eq]))]
      with x hx h
    exact ⟨_,h,hx⟩
  have md : D ⊆ Ω ∩ (range CoilControl.link)ᶜ := image_subset_iff.mpr mem
  have axis (t : ℝ) : circle t ∈ D :=
    ⟨(t,0,0),by simp [tubeParams,sq_pos_of_pos pd],chart.axis t⟩
  have v := (subtract_link_explicit (vac.mono op (md.trans inter_subset_left))
    (md.trans inter_subset_right) axis pm).1
  obtain ⟨h,dh⟩ := chart_subtract chart vac pd mem pm
  obtain ⟨F,c,cc,cu,cv,ca,lay⟩ := o.gradient_layer out cp solve sub v
    (h := h) (by rintro _ ⟨p,hp,rfl⟩; exact dh p hp) inc pm
  refine ⟨F,c,cc,cu,cv,ca,?_⟩
  intro y hy
  have e : H y - linkField μ I y = _ := lay hy
  have sc : I • filamentField μ 1 CoilControl.link 0 (2*π) y = linkField μ I y := by
    unfold linkField filamentField
    rw [smul_smul]
    congr 1
    ring
  dsimp only at e ⊢
  rw [sc,← e,add_sub_cancel]

end Persist.CurvedFace
end PlasmaLean.Circular.Construction.Flow
