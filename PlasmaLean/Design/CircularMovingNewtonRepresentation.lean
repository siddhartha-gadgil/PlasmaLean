/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingNewtonLimit
public import PlasmaLean.Design.CircularStackPolePair

/-! # Exterior representation by the Newtonian kernel -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.CoilControl.Newtonian
open Fields Set Filter Topology MeasureTheory Metric
open Fields.QSRank Forms Vacuum SmoothBoundary


open Construction.Flow Construction.Flow.Persist Axis Construction.Flow.PhaseData

theorem represents (i : CurvedFace)
    (out : i.Outward (core i.R i.z)) (axis : circle 0 ∈ core i.R i.z)
    (cp : IsCompact (closure (core i.R i.z)))
    (a : HarmonicSide (core i.R i.z)ᶜ)
    (ma : MemLp a.Y 2 (volume.restrict (core i.R i.z)ᶜ)) : Represents i a mass := by
  intro y hy
  obtain ⟨δ,pd,sub⟩ := Metric.isOpen_iff.mp isClosed_closure.isOpen_compl y hy
  have bd (x) (hx : x ∈ closure (core i.R i.z)) : δ ≤ ‖x-y‖ := by
    by_contra! h
    exact sub (show x ∈ ball y δ by rwa [mem_ball,dist_eq_norm]) hx
  refine tendsto_nhds_unique tendsto_const_nhds ((density_limit y a.cu.continuous).congr' ?_)
  filter_upwards [self_mem_nhdsWithin,(eventually_lt_nhds pd).filter_mono nhdsWithin_le_nhds]
    with r hr rd
  change 0 < r at hr
  let D := (core i.R i.z)ᶜ
  let b := pole D y hr
  have v (q) := pole_outside D y hr (rd.le.trans (bd (i.toTestFace.map q) (by
    rw [i.closure_core_eq out]; exact Or.inr (mem_range_self _))))
  have ev : b.u ∘ i.toTestFace.map = (fun x => 1 / ‖x-y‖) ∘ i.toTestFace.map :=
    funext fun q => (v q).1
  have ef : SmoothBoundary.flux i b.Y = SmoothBoundary.flux i (fun x => -inverseCube (x-y)) := by
    funext q
    simp only [SmoothBoundary.flux,b,(v q).2]
  have eq : EqOn (fieldDiv (a.potential.pairFlux b)) (fun x => a.u x * -density y r x) D := by
    intro x hx
    rw [Potential.pair_div _ _ x hx]
    change a.u x * fieldDiv (pole D y hr).Y x - b.u x * fieldDiv a.Y x = _
    rw [pole_div,a.harm x hx,mul_zero,sub_zero]
    rfl
  have op : IsOpen (core i.R i.z) :=
    i.emb.periodicTorus.isCompact_range_torusMap.isClosed.isOpen_compl.pathComponentIn _
  have ae : fieldDiv (a.potential.pairFlux b) =ᵐ[volume.restrict D] (fun x => a.u x * -density y r x) := (ae_restrict_mem (μ := (volume : Measure Space)) op.measurableSet.compl).mono
    (fun _ hx => eq hx)
  have ig : IntegrableOn (fieldDiv (a.potential.pairFlux b)) D :=
    (density_integrable y hr a.cu.continuous).integrableOn.congr ae.symm
  have idn := source_identity i out axis cp a.potential b ma
    ((pole_memLp D y hr).restrict _) (pole_pos D y hr) ig
  rw [ev,ef,integral_congr_ae ae] at idn
  refine Eq.trans ?_ idn.symm
  symm
  apply setIntegral_eq_integral_of_forall_compl_eq_zero
  intro x hx
  have h := not_not.mp hx
  simp [density_zero hr (rd.le.trans (bd x (subset_closure h)))]

end PlasmaLean.Circular.CoilControl.Newtonian
