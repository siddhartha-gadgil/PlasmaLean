/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphAuditSectionGeometry
public import PlasmaLean.Design.CircularMovingGraphAuditSweepPrescribed

/-! # Two prescribed analytic interior tori for the same reference field -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
open Set Filter Topology Fields MeasureTheory Real
open scoped Interval
open PolynomialField Vacuum Design.RationalStellarator Real Rotation
open Harmonic Axis Control Forms Contract CircleEquation
open PlasmaLean.Circular.CoilControl.Newton

open PhaseData Stress Metric Persist

open CoilControl

namespace ReferenceAudit

/-- The interior tori for any of the reference choices above. There is a
single pair in each requested small tube, valid for every positive scale.
The persistence estimate tests the field values on the compact set only. -/
theorem tori {P : Poly} {S w : ℝ → ℝ → ℝ} {κ η : ℝ} (h : Basis P S w κ η)
    {ε : ℝ} (pe : 0 < ε) :
    ∃ (i o : InteriorSeed P) (e₀ e₁ e₂ : ℝ),
      0 < e₀ ∧ e₀ < e₁ ∧ e₁ < e₂ ∧ e₂ < 1 ∧
      {x | infDist x mirrorAxis ≤ e₂} ⊆ core S w ∩ {x | infDist x mirrorAxis < ε} ∧
      i.collar ⊆ {x | infDist x mirrorAxis ∈ Ioo e₀ e₁} ∧
      o.collar ⊆ {x | infDist x mirrorAxis ∈ Ioo e₁ e₂} ∧
      Disjoint i.collar o.collar ∧ Torus i ∧ Torus o ∧
      closure (core i.R i.z) ⊆ core o.R o.z ∧ core i.R i.z ⊂ core o.R o.z ∧
      closure (core o.R o.z) ⊆ core S w ∧
      ∀ K : Set Space, IsCompact K → {x | infDist x mirrorAxis ≤ e₂} ⊆ interior K →
      ∀ l : ℝ, 0 < l → ∃ δ : ℝ, 0 < δ ∧
        ∀ {V : Set Space} {F : Space → Space}, VacuumField V F → K ⊆ V →
          (∀ x ∈ K, ‖F x - (l • target P) x‖ < δ) → AxisAudit.SolidPair i o F (interior K) := by
  obtain ⟨d,pd,good⟩ := disk_return h.harmonic h.fits h.vacuum.isOpen circle_mem
  obtain ⟨_,pos,all⟩ := fields_mem good
  have disk := all _ h.vacuum (fun _ _ => by simp [pos])
  obtain ⟨r,pr,tube⟩ := h.tube
  let V := core S w ∩ {x | infDist x mirrorAxis < ε}
  have sub : {x | infDist x mirrorAxis < min r ε} ⊆ V :=
    fun x hx => by
      have h₁ : infDist x mirrorAxis < min r ε := hx
      exact ⟨tube (lt_min_iff.mp h₁).1,(lt_min_iff.mp h₁).2⟩
  obtain ⟨i,o,a,b,c,pa,ab,bc,unit,zone,ci,co,si,so,dis,_,nest,strict,out,li,lo⟩ :=
    interior_radial_pair h.small h.harmonic (lt_min pr pe) sub pd
  obtain ⟨fi,fo⟩ := Solid.reference_pair i o pa ab bc unit ci co
  have inside : V ⊆ domain := inter_subset_left.trans (subset_closure.trans h.regular)
  refine ⟨i,o,a,b,c,pa,ab,bc,unit,zone,ci,co,dis,torus i pa ci h.vacuum (si.trans inside) li disk fi,
    torus o (pa.trans ab) co h.vacuum (so.trans inside) lo disk fo,nest,strict,
    out.trans inter_subset_left,?_⟩
  intro K cp tk l pl
  exact AxisAudit.prescribed h.harmonic i o pa ab bc unit ci co cp tk pl
end ReferenceAudit

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
