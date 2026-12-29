/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialCollarUniform

/-! # Area growth of total energy in the disturbance region -/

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
open MaxwellGroup Column

namespace CollarEnergy

variable {τ b c : ℝ} (d : Device τ b) (x : Zone d.a c 1) (y : Zone d.a c 0.9)
    (ε : ℝ) (P : Parameters) (P₀ R N Q : ℝ)

/-- The constant precedes all diffusion strengths and subsequent trajectory
choices. Kinetic energy, rest masses and the dynamical Maxwell field are
counted on the very same closed collar. -/
def AreaBound (K Λ : ℝ) : Prop :=
  ∀ {L C tol : ℝ} {s : Sensors} {α : Fin 6 → ℝ}, (∀ i, 0 ≤ α i) →
  ∀ (r : MeteredRun d.v d.H x y ε P P₀ R N Q L s (fun i z => α i/z^3) d.W C Λ tol),
  ∀ t ∈ Icc (0:ℝ) 10, (∫ z in collar d.v Λ 23, cost r t z) ≤ K * Λ^2

theorem volume_bound :
    ∃ M, 0 < M ∧ ∀ᶠ Λ : ℝ in atTop, volume.real (collar d.v Λ 23) ≤ M * Λ^2 := by
  obtain ⟨M,pm,e⟩ := common_tube (regular_core d.v.dom.inner d.v.dom.ci)
    (regular_core d.v.dom.outer d.v.dom.co) Cuts.empty (by simp)
    d.v.dom.nested (by norm_num : (0:ℝ) < 23)
  refine ⟨M,pm,?_⟩
  filter_upwards [e] with Λ h
  obtain ⟨bad,b⟩ := h
  have sub : collar d.v Λ 23 ⊆ bad := by
    rw [MeteredRun.collar,cthickening_union]
    exact union_subset b.inner b.outer
  exact (measureReal_mono sub b.finite).trans b.size

theorem area (h : Reference d x y ε P P₀ R N Q) (pm : 0 ≤ P.A+10*N) :
    ∃ K, 0 ≤ K ∧ ∀ᶠ Λ : ℝ in atTop, AreaBound d x y ε P P₀ R N Q K Λ := by
  obtain ⟨K,pk,e⟩ := uniform d x y ε P P₀ R N Q h pm
  obtain ⟨M,p,g⟩ := volume_bound d
  refine ⟨K*M,by positivity,?_⟩
  filter_upwards [e,g,eventually_gt_atTop (0:ℝ)] with Λ u v pl
  intro L C tol s α a r t ht
  have j := collar_compact d.v pl 23
  rw [mul_assoc]
  exact (u a r j.measurableSet j.measure_lt_top.ne Subset.rfl t ht).trans
    (mul_le_mul_of_nonneg_left v pk)

end CollarEnergy
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
