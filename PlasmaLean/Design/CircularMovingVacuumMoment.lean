/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingChargeMoment
public import PlasmaLean.Design.CircularMovingInteriorGreen

/-! # The incident field from interior Green data -/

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

theorem vacuum_moment (o : CurvedFace) (out : o.Outward (core o.R o.z))
    (cp : IsCompact (closure (core o.R o.z)))
    {Ω : Set Space} {H : Space → Space}
    (pos : ∀ a u, 0 < o.R a u)
    (thin : ∀ x ∈ closure (core o.R o.z), Metric.infDist x mirrorAxis < 1)
    (sub : closure (core o.R o.z) ⊆ Ω) (vac : VacuumField Ω H)
    {μ : ℝ} (pm : 0 < μ) :
    let I := toroidalPeriod H o.R o.z 0 / axisPeriod (linkField μ 1)
    ∃ w : AnglePoint → Space, Continuous w ∧
      EqOn H (fun y => I • filamentField μ 1 CoilControl.link 0 (2*π) y +
        ∫ q, fderiv ℝ inverseCube (y-o.toTestFace.map q) (w q) ∂cellMeasure)
        (core o.R o.z) := by
  intro I

  have cover : range o.toTestFace.map ⊆ closure (core o.R o.z) := by
    rw [o.closure_core_eq out]
    exact subset_union_right
  have ne : (core o.R o.z).Nonempty := by
    obtain ⟨r,pr,go⟩ := out
    exact ⟨_,(go _ ⟨half_pos pr,half_lt_self pr⟩ 0).1⟩
  have axis : circle 0 ∈ core o.R o.z :=
    mem_pathComponentIn_self (pathComponentIn_nonempty_iff.mp ne)
  have dom : closure (core o.R o.z) ⊆ domain :=
    fun x hx => tube_domain (thin x hx) (le_refl (Metric.infDist x mirrorAxis))
  have zero := core_poloidal o out axis cp pos dom vac sub
  have small := o.thin_of_cover pos cover thin
  obtain ⟨f,cf,df⟩ := o.subtract_trace vac (fun p => sub (cover (mem_range_self p))) small zero pm
  let D := Ω ∩ (range CoilControl.link)ᶜ
  have off : closure (core o.R o.z) ⊆ D := by
    refine subset_inter sub ?_
    rintro _ hx ⟨t,rfl⟩
    exact (link_ok thin).2.2.2.1 t hx
  have op : IsOpen D := vac.isOpen.inter (link_vacuum μ I).isOpen
  have vl : VacuumField D (linkField μ I) :=
    (link_vacuum μ I).mono op inter_subset_right
  have v : VacuumField D (H - linkField μ I) := by
    simpa only [neg_one_smul,sub_eq_add_neg] using
      (vac.mono op inter_subset_left).add (vl.smul (-1))
  obtain ⟨U,h,ou,su,ud,dh⟩ := o.glue_potential out v off cf df
  obtain ⟨a,ea,_⟩ := o.double_extension cp su (v.mono ou ud) dh
  obtain ⟨w,cw,rep⟩ := Newtonian.charge_moment o a
    (Newtonian.interior_flux_zero o out axis cp a)
    (Newtonian.interior_green_gradient o out axis cp a)
  refine ⟨w,cw,?_⟩
  intro y hy
  have e : H y - linkField μ I y = _ := (ea (subset_closure hy)).symm.trans (rep y hy)
  have sc : I • filamentField μ 1 CoilControl.link 0 (2*π) y = linkField μ I y := by
    unfold linkField filamentField
    rw [smul_smul]
    congr 1
    ring
  dsimp only at e ⊢
  rw [sc,← e,add_sub_cancel]

end Persist.CurvedFace
end PlasmaLean.Circular.Construction.Flow
