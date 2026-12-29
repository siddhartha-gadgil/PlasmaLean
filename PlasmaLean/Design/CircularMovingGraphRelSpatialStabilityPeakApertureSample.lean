/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialStabilityPeakApertureMeter

/-! # Reindexing one extracted pulse with a different sensor -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Pulse
open Fields MeasureTheory Set Filter Topology Metric MaxwellGroup Flight Flight.Species RelJump
open scoped NNReal RealInnerProductSpace ContDiff

open Average (Spacetime BoundedBox Channel)
open GraphMetric GraphMetric.LaunchCap CoilControl

open Rel.Transfer (Sensors)
open Rel.Kernel.Local.Reaction

variable {S L C : ℝ} {a : ℕ → Space} {s : Sensors} {P' : Parameters}
    {F : Fin 6 → ℕ → Spacetime → Space → ℝ} {z : ℕ → ℕ}
    {g : Fin 6 → Spacetime → Space → ℝ}

/-- Relabel a subsequence of the actual extraction, keeping every
representative and the limit. The replacement sensor needs the same
phase ceiling and continuous windows. -/
theorem Sample.resample {τ : ℕ → ℝ} {f : ℕ → ℝ → Total}
    (w : Sample τ f S L C a s P' F z g) {s' : Sensors} (box : s'.v.M = s.v.M)
    (fast : Continuous s'.w.χ) (outer : Continuous s'.v.χ) {φ : ℕ → ℕ}
    (l : StrictMono φ) :
    Sample (τ ∘ z ∘ φ) (f ∘ z ∘ φ) S L C (a ∘ z ∘ φ) s' P'
      (fun i => F i ∘ z ∘ φ) id g := by
  have t : ∀ᵐ x ∂volume.restrict (slab S), TestsAt L (centered F a (z ∘ φ)) g x :=
    w.tests.mono fun _ e i ψ h => (e i ψ h).comp l.tendsto_atTop
  have o := w.observations
  have u : Observations (volume.restrict (slab S)) P' s' L C (aligned τ F a (z ∘ φ)) g := by
    refine ⟨fun i n => o.joint i (φ n),o.meas,?_,
      fun i e n => o.fuel i e (φ n),o.coarse,fun i => (o.moments i).mono fun _ h ψ e =>
        (h ψ e).comp l.tendsto_atTop⟩
    intro i n
    rw [box]
    exact o.box i (φ n)
  exact ⟨strictMono_id,fun r hr => (w.mono.comp l).tendsto_atTop.eventually (w.reach r hr),
    fun n => w.cap (z (φ n)),fun i n => w.meas i (z (φ n)),fun i n => w.integrable i (z (φ n)),
    fun i n => w.represents i (z (φ n)),fun i n => w.out i (z (φ n)),w.bound,t,
    throughout_of_slab t,u,u.regional fast outer⟩

end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Pulse
