/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialCanonicalLaunch
public import PlasmaLean.Design.CircularMovingGraphRelSpatialQuantified

/-! # Transfer to canonical measured representatives -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
open Bath.Burn Bath.Burn.Rel Rel.Mild CoilControl
open Rel.Kernel.Local.Reaction (Parameters)
open Rel.Transfer (Sensors)
open Fields MeasureTheory Set Filter Topology Metric Flight Flight.Species
open Pulse Cuts PhaseData
open Burn.Operating hiding I Layer SpatialLedger SpatialErrors

variable {K : Set Space} {l : ℝ} {j : Jet K 0} {A₀ B₀ D₀ E₀ : AnglePoint → Space}
    {a : Rel.Kernel.Preparation} {c ε : ℝ} {H : Space → Space}
    {v : TraceVacuum l j A₀ B₀ D₀ E₀} {x : Rel.Kernel.Zone a c 1} {y : Rel.Kernel.Zone a c 0.9}

open Bath.Burn.Retain PlasmaLean.Contract

variable {P : Parameters} {P₀ R N Q L C Λ : ℝ} {s : Sensors}
    {rate : Fin 6 → ℝ → ℝ} {W B : Set Space} {lo hi : ℝ}

/-- Every metered realization, even one obtained with another uniform
ceiling, can be represented with the fixed launch datum. No change of
the complete solution or of the simultaneous phase cells is needed. -/
def CanonicalTransfer (v : TraceVacuum l j A₀ B₀ D₀ E₀) (H : Space → Space)
    (x : Rel.Kernel.Zone a c 1) (y : Rel.Kernel.Zone a c 0.9)
    (ε : ℝ) (P : Parameters) (P₀ R N Q L : ℝ) (s : Sensors)
    (rate : Fin 6 → ℝ → ℝ) (W : Set Space) (C Λ : ℝ) : Prop :=
  ∀ {D : ℝ} (r : MeteredRun v H x y ε P P₀ R N Q L s rate W D Λ),
    ∃ z : MeteredRun v H x y ε P P₀ R N Q L s rate W C Λ,
      z.Canonical ∧ z.run = r.run ∧ z.cells = r.cells

/-- The quantitative plan covers the complete family, including a canonical
realization of every trajectory. -/
def CanonicalAt (v : TraceVacuum l j A₀ B₀ D₀ E₀) (H : Space → Space)
    (x : Rel.Kernel.Zone a c 1) (y : Rel.Kernel.Zone a c 0.9)
    (ε : ℝ) (P : Parameters) (P₀ R N Q L : ℝ) (s : Sensors)
    (rate : Fin 6 → ℝ → ℝ) (W B : Set Space) (lo hi C Λ : ℝ) : Prop :=
  MeasuredAt v H x y ε P P₀ R N Q L s rate W B lo hi C Λ ∧
  CanonicalTransfer v H x y ε P P₀ R N Q L s rate W C Λ

theorem CanonicalTransfer.measured {B₀ : Set Space} {u v₀ C₀ : ℝ}
    (h : CanonicalTransfer v H x y ε P P₀ R N Q L s rate W C Λ)
    (m : MeasuredAt v H x y ε P P₀ R N Q L s rate W B₀ u v₀ C₀ Λ)
    {ha : a.Sharp} {p : PulsePlan x y (core v.R v.z) (core v.S v.w) W B lo hi C Λ}
    (q : p.Accurate ha) :
    CanonicalAt v H x y ε P P₀ R N Q L s rate W B lo hi C Λ := by
  obtain ⟨pl,_,⟨r⟩,onto,_⟩ := m
  obtain ⟨z,_⟩ := h r
  refine ⟨⟨pl,p,⟨z⟩,?_,PulsePlan.Accurate.quantified (ha:=ha) (p:=p) q p.serves⟩,h⟩
  intro run
  obtain ⟨e,eq⟩ := onto run
  obtain ⟨t,_,te,_⟩ := h e
  exact ⟨t,te.trans eq⟩

theorem CanonicalAt.surjective
    (h : CanonicalAt v H x y ε P P₀ R N Q L s rate W B lo hi C Λ) :
    Function.Surjective (fun z : {r : MeteredRun v H x y ε P P₀ R N Q L s rate W C Λ //
      r.Canonical} => z.val.run) := by
  intro run
  obtain ⟨_,_,_,onto,_⟩ := h.1
  obtain ⟨e,eq⟩ := onto run
  obtain ⟨z,d,t,_⟩ := h.2 e
  exact ⟨⟨z,d⟩,t.trans eq⟩

/-- A single observation on the whole family records the canonical
representative of each trajectory satisfying the same test. -/
theorem CanonicalAt.observation
    (h : CanonicalAt v H x y ε P P₀ R N Q L s rate W B lo hi C Λ)
    (plant : Plant) (safe : plant.Safe) :
    ∃ p : PulsePlan x y (core v.R v.z) (core v.S v.w) W B lo hi C Λ,
    ∃ o : Observation p.U (Dilation.back (SI.light*Λ) ⁻¹' W) 10 ε
      (MeteredRun v H x y ε P P₀ R N Q L s rate W C Λ),
    ∀ {D : ℝ} (r : MeteredRun v H x y ε P P₀ R N Q L s rate W D Λ),
      ∃ z : MeteredRun v H x y ε P P₀ R N Q L s rate W C Λ,
        z.Canonical ∧ z.run = r.run ∧ z.cells = r.cells ∧
        o.solves z ∧ o.charge z = z.input.state.charge ∧ o.field z = z.system.E ∧
        p.Readings z (o.history z) ∧ o.kinetics.Matches (o.history z) ∧
        Operation.PlantReadings plant (o.history z) := by
  obtain ⟨_,p,_,_,q⟩ := h.1
  obtain ⟨o,k⟩ := q plant safe
  refine ⟨p,o,?_⟩
  intro D r
  obtain ⟨z,d,e,c⟩ := h.2 r
  exact ⟨z,d,e,c,k z⟩

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
