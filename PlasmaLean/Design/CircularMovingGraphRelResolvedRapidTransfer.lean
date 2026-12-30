/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedRapidTarget

/-! # First contacts and entries for an arbitrary rapid detector -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
open Fields MeasureTheory Set Filter Topology Metric
open Bath.Burn Bath.Burn.Rel
open scoped NNReal ENNReal ContDiff RealInnerProductSpace
open Layer Flight.Species Kernel
namespace Matched.Resolved

open Rel.Mild Mild.Pulse Spatial Cuts MaxwellGroup
open scoped Classical Interval
namespace Orbit
open Gross.Tree.Kinetic
open Bath.Burn.Retain

open Gross Gross.Tree Transition
open Rel.Mild.Column.Change Rel.Mild.Column.Change.Harmonic
namespace Magnetic.Rapid

variable {W D U : Set Space} {y : SI.System W} {i : Fin 4}
    {B : Space → Space} {k : Collar B} {ℓ r P V t L : ℝ} {s : Phase}

variable {u : Jet Phase} {R : Measure Book}

theorem detect (a₀ : Probe k i y ℓ P r u)
    (g : Gross.Tree.Kinetic.Process D y i R)
    (c : ∀ᵐ z ∂R, Cap k ℓ z P) (b : U ⊆ k.sheet) :
    ∀ᵐ z ∂R, z ∈ reaching U ℓ → ∃ t ∈ Icc (z first).1 (z last).1 ∩ I,
      u.1 (travel z t) ≤ r^2 := by
  filter_upwards [c,g.histories] with z a d
  rintro ⟨t,j,p⟩
  have w (s : Stamp) : (z s).1 ∈ I := by
    rw [← d.2.1]
    exact (d.2.2.2.2.2.1 _ s.property).1
  exact ⟨t,⟨j,Icc_subset_Icc (w first).1 (w last).2 j⟩,
    a₀.contact _ (b p) (a t j (b p).1)⟩

theorem localized_entries (a₀ : Probe k i y ℓ P r u)
    (g : Gross.Tree.Kinetic.Process D y i R)
    (c : ∀ᵐ s ∂Gross.Tree.Kinetic.incoming D y i 0 10, s ∈ zoneCap k ℓ P) :
    (Gross.Tree.Kinetic.incoming D y i 0 10).real
        {s | u.1 s < 4*r^2} ≤ R.real (arriving (shell k ℓ r)) := by
  have := g.finite
  have m₀ : MeasurableSet {s : Phase | s.2.1 ∈ shell k ℓ r} :=
    (shell_meas k ℓ r).preimage measurable_snd.fst
  change _ ≤ (R ((fun z => z first) ⁻¹' {s : Phase | s.2.1 ∈ shell k ℓ r})).toReal
  rw [← Measure.map_apply (measurable_pi_apply first) m₀]
  have f := measure_ne_top (R.map (fun z => z first)) {s : Phase | s.2.1 ∈ shell k ℓ r}
  rw [Gross.Tree.Kinetic.incoming,← g.entries] at c ⊢
  apply ENNReal.toReal_mono f
  apply measure_mono_ae
  filter_upwards [c] with s j
  intro e
  have a : u.1 s < 4*r^2 := e
  exact a₀.entries _ j a

end Magnetic.Rapid
end Orbit
end Matched.Resolved
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
