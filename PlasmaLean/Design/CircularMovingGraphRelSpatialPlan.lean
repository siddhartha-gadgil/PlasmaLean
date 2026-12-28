/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialMicroscopic

/-! # One operational test at the physical device scale -/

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

/-- All geometric choices are made at physical length before a run is
selected. One observation map handles every input satisfying the same bound. -/
structure PulsePlan (x : Rel.Kernel.Zone a c 1) (y : Rel.Kernel.Zone a c 0.9)
    (I O W B : Set Space) (u v C Λ : ℝ) where
  E : Set Space
  U : ℝ → Set Space
  grid : Finset (Fin 3 → ℤ)
  labels : Observes I O W B u v (SI.light*Λ) E U
  mesh : Grid E (Dilation.back (SI.light*Λ) ⁻¹' W) grid
  buffer : cthickening (SI.light*13) (Dilation.back (SI.light*Λ) ⁻¹' O) ⊆ E
  observe : ∀ {ε : ℝ} {Z : Type} (s : Z → SI.Input (Dilation.back (SI.light*Λ) ⁻¹' W)),
    (∀ i, (s i).Valid x y (Dilation.back (SI.light*Λ) ⁻¹' I)
      (Dilation.back (SI.light*Λ) ⁻¹' O) (SI.light*13) C ε) →
    ∀ p : Plant, p.Safe →
    ∃ o : Observation U (Dilation.back (SI.light*Λ) ⁻¹' W) 10 ε Z, ∀ i,
      o.solves i ∧ o.charge i = (s i).state.charge ∧ o.field i = (s i).thermal.E ∧
      Passed labels.cuts (s i).state.signals (s i).thermal.meter grid (SI.light*Λ)
        (Cuts.electric U ε (s i).state.charge) (o.history i) ∧ o.kinetics.Matches (o.history i)

theorem pulse_plans {I O W : Set Space}
    (k : SI.KineticTest x y I O W (SI.light*13)) :
    ∃ B, Regular B ∧ closure B ⊆ I ∧ ∃ u v : ℝ, 0 < u ∧ u < v ∧
      ∀ C : ℝ, ∀ᶠ Λ : ℝ in atTop, Nonempty (PulsePlan x y I O W B u v C Λ) := by
  obtain ⟨B,b,i,u,v,pu,uv,h⟩ := k
  refine ⟨B,b,i,u,v,pu,uv,fun C => ?_⟩
  have g : Tendsto (fun Λ : ℝ => SI.light*Λ) atTop atTop :=
    tendsto_id.const_mul_atTop Spatial.light_pos
  filter_upwards [g.eventually (h C)] with Λ a
  obtain ⟨E,U,j,n,m,t,r⟩ := a
  exact ⟨⟨E,U,j,n,m,t,r⟩⟩

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
