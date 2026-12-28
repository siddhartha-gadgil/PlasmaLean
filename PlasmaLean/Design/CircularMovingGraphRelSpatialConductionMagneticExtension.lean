/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import Mathlib.Topology.TietzeExtension
public import PlasmaLean.Design.CircularMovingGraphRelSpatialConductionMagneticCone

/-! # A bounded continuous magnetic coefficient on physical space -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
open Bath.Burn Bath.Burn.Rel Rel.Mild CoilControl
open Rel.Kernel.Local.Reaction (Parameters)
open Rel.Transfer (Sensors)
open Fields MeasureTheory Set Filter Topology Metric Flight Flight.Species
open Pulse Cuts PhaseData
open Burn.Operating hiding I Layer SpatialLedger SpatialErrors

open Spatial Stress Forms Contract Design.RationalStellarator PolynomialField
open Rel.Kernel Vacuum Bath.Burn.Retain MeteredRun
open scoped NNReal RealInnerProductSpace
open scoped ContDiff ENNReal

namespace Conduction
open Rel.Transfer Rel.Kernel.Local.Reaction Planar.Kinetic

open Metric Axis

variable {τ b c ε h η U Λ r A : ℝ} {d : Device τ b}
    {x : Zone d.a c 1} {y : Zone d.a c 0.9}
    {P : Parameters} {P₀ R N Q L C tol : ℝ} {s : Sensors} {rate : Fin 6 → ℝ → ℝ}


/-- Extend a continuous quantity on a compact set to all of space,
preserving a lower bound of four and some finite upper bound. -/
private theorem extend_clamped {S : Set Space} {f : Space → ℝ}
    (cp : IsCompact S) (cf : ContinuousOn f S) :
    ∃ (M : ℝ) (F : Space → ℝ), 4 ≤ M ∧ Continuous F ∧
      (∀ x, 4 ≤ F x ∧ F x ≤ M) ∧ ∀ x ∈ S, F x = max 4 (f x) := by
  have ch : ContinuousOn (fun x => max 4 (f x)) S := (continuousOn_const (c:=(4:ℝ))).sup cf
  obtain ⟨m,hm⟩ := cp.bddAbove_image ch
  let h : C(S,ℝ) := ⟨_,ch.domRestrict⟩
  have b (x : S) : h x ∈ Icc 4 (max 4 m) :=
    ⟨le_max_left _ _,(hm (mem_image_of_mem _ x.property)).trans (le_max_right _ _)⟩
  obtain ⟨F,bd,e⟩ := h.exists_restrict_eq_forall_mem_of_closed b
    ⟨4,le_rfl,le_max_left _ _⟩ cp.isClosed
  exact ⟨max 4 m,F,le_max_left _ _,F.continuous,bd,
    fun x hx => DFunLike.congr_fun e ⟨x,hx⟩⟩

/-- One extension in reference coordinates works for every physical
size and realization of the device at this permittivity. The floor
outside the high-field region is auxiliary. -/
theorem reference_extension (d : Device τ b) (ε : ℝ) :
    ∃ (M : ℝ) (G : Space → ℝ), 4 ≤ M ∧ Continuous G ∧
      (∀ y, 4 ≤ G y ∧ G y ≤ M) ∧
      ∀ y ∈ core d.v.R d.v.z, G y = max 4 (‖magneticUnit ε • d.v.field d.H y‖^2) := by
  classical
  have c := d.v.coreVac.contDiffOn.continuousOn.mono d.v.dom.first
  have h := ((continuousOn_const (c := magneticUnit ε)).smul c).norm.pow 2
  obtain ⟨M,G,pm,cg,b,e⟩ := extend_clamped d.v.dom.ci h
  refine ⟨M,G,pm,cg,b,?_⟩
  intro y hy
  rw [e y (subset_closure hy),TraceVacuum.field,piecewise_eq_of_mem _ _ _ hy]
  rfl

end Conduction
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
