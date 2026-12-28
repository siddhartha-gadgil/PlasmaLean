/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelColumnRealize
public import PlasmaLean.Design.CircularMovingGraphRelDiscrepancyRun
public import PlasmaLean.Design.CircularMovingGraphRelDiscrepancyTubePrefix
public import PlasmaLean.Design.CircularMovingGraphRelDiscrepancyExteriorAcross
public import PlasmaLean.Design.CircularMovingGraphRelColumnInventorySide
public import PlasmaLean.Design.CircularMovingGraphRelCapStopControlled

/-! # Uniform trace bounds and launch geometry for the planar sheets -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
open Bath.Burn Bath.Burn.Rel Rel.Mild CoilControl
open Rel.Kernel.Local.Reaction (Parameters)
open Rel.Transfer (Sensors)
open Rel.Transfer.Sensors (shift)
open Fields MeasureTheory Set Filter Topology Metric MaxwellGroup Flight Flight.Species RelJump
open scoped NNReal RealInnerProductSpace ContDiff

open scoped Interval


variable {K : Set Space} {l : ℝ} {j : Jet K 0} {A₀ B₀ D₀ E₀ : AnglePoint → Space}
    {a : Rel.Kernel.Preparation} {c : ℝ} {H : Space → Space}
    {v : TraceVacuum l j A₀ B₀ D₀ E₀} {x : Rel.Kernel.Zone a c 1} {y : Rel.Kernel.Zone a c 0.9}
    {e T P₀ R N Q L : ℝ} {p : 0 ≤ T} {P : Parameters}
    {rate : Fin 6 → ℝ → ℝ}


open Pulse.Discrepancy.Exterior Pulse.Exterior RelBackground Column
open Average (Spacetime)
variable {h : ∀ i, Measurable (rate i)} {Λ δ ε : ℕ → ℝ}
    {k : ℕ → MaxwellGroup.Kernel} {s : Sensors} {C₀ : ℝ}
    {i o : CurvedFace} {Ψ : Space ≃ₜ Space} {U V A W : Set Space}
    {μ p₁ p₂ β C₁ : ℝ}

open Pulse.Discrepancy Pulse.Transport Column.Sheet Planar
open PlanarCap Rel.Kernel.Local.Reaction
namespace SheetRun
variable {τ M P' D Z : ℝ} {B : ℝ → Space} {l₀ r₀ : Seed (charges e)}
    {C : ℝ} {S : ℝ} {a₀ : Space} {R' T' : ℝ} {I O : Set Space} {y₀ : Space}

open Pulse.Discrepancy.Comparison Column.Change

/-- A single field ceiling valid over both entire sheets. -/
structure TraceBound (v : TraceVacuum l j A₀ B₀ D₀ E₀) (H : Space → Space)
    (i o : CurvedFace) (Ψ : Space ≃ₜ Space) (D : ℝ) : Prop where
  positive : 0 ≤ D
  core : ∀ q, ‖v.F (movedPoint Ψ i q)‖ ≤ D
  inside : ∀ q, ‖v.G (movedPoint Ψ i q)‖ ≤ D
  outside : ∀ q, ‖v.G (movedPoint Ψ o q)‖ ≤ D
  vacuum : ∀ q, ‖(H+v.correction.Y) (movedPoint Ψ o q)‖ ≤ D

theorem trace_bound (wall : WallData v H μ p₁ p₂ β i o U V A W Ψ C₁) :
    ∃ D, TraceBound v H i o Ψ D := by
  have a := v.dom.inner.periodicTorus.isCompact_range_torusMap
  have b := v.dom.outer.periodicTorus.isCompact_range_torusMap
  obtain ⟨s,p⟩ := a.exists_bound_of_continuousOn
    (v.coreVac.contDiffOn.continuousOn.mono (fun _ hx => (v.dom.inside hx).1))
  obtain ⟨t,q⟩ := a.exists_bound_of_continuousOn
    (v.shellVac.contDiffOn.continuousOn.mono (fun _ hx => (v.dom.inside hx).2))
  obtain ⟨r,k⟩ := b.exists_bound_of_continuousOn
    (v.shellVac.contDiffOn.continuousOn.mono (fun _ hx => (v.dom.outside hx).1))
  have hh : ContinuousOn H (range (Forms.torusMap v.S v.w)) :=
    fun x hx => ((tangential wall 0).1 x (v.dom.outside hx).2).continuousWithinAt
  obtain ⟨w,n⟩ := b.exists_bound_of_continuousOn (hh.add v.correction.cy.continuous.continuousOn)
  refine ⟨max 0 (max (max s t) (max r w)),le_max_left ..,?_,?_,?_,?_⟩
  · rw [wall.first]
    exact fun z => (p _ (mem_range_self z)).trans (by grind)
  · rw [wall.first]
    exact fun z => (q _ (mem_range_self z)).trans (by grind)
  · rw [wall.last]
    exact fun z => (k _ (mem_range_self z)).trans (by grind)
  · rw [wall.last]
    exact fun z => (n _ (mem_range_self z)).trans (by grind)

theorem cap_le (pt : 0 < τ) (length : τ ≤ 10) (pd : 0 ≤ D) :
    referenceCap e M P' D τ P ≤ referenceCap e M P' D 10 P := by
  have a := launchEnvelope_nonneg M P'
  have h := P.nonneg.2.2.2
  unfold referenceCap drivenEnvelope Kinetic.ceiling
  gcongr

theorem setup {n w X Y : Space} (unit : ‖n‖ = 1)
    (hx : ⟪X,n⟫ = 0) (hy : ⟪Y,n⟫ = 0)
    (bx : ‖X‖ ≤ D) (by' : ‖Y‖ ≤ D) :
    ∃ (c₀ : Coordinates) (B : ℝ → Space), c₀.origin = -w ∧ c₀.O n = -Coordinates.vertical ∧
      (∀ x, c₀.axial x = -⟪n,w+x⟫) ∧
      (∀ y, B y = c₀.O (if y < 0 then X else Y)) ∧ Measurable B ∧
      (∀ y, ‖B y‖ ≤ D) ∧ (∀ y, B y 2 = 0) := by
  obtain ⟨c₀,o,e,ax⟩ := Coordinates.align unit w
  have h (x : Space) (p : ⟪x,n⟫ = 0) : c₀.O x 2 = 0 := by
    rw [← c₀.O.inner_map_map x n,e,inner_neg_right,real_inner_comm,Coordinates.vertical_inner] at p
    exact neg_eq_zero.mp p
  refine ⟨c₀,fun y => c₀.O (if y < 0 then X else Y),o,e,ax,fun y => rfl,
    c₀.O.continuous.measurable.comp (Measurable.ite measurableSet_Iio measurable_const measurable_const),
    fun y => ?_,fun y => ?_⟩
  · rw [c₀.O.norm_map]
    split <;> assumption
  · apply h
    split <;> assumption

end SheetRun
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
