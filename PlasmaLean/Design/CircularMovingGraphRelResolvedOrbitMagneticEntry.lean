/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedOrbitMagneticCreation
public import PlasmaLean.Design.CircularMovingGraphRelResolvedMaximalLocalized

/-! # Localize every contact and every generator cost to the same physical strip -/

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
namespace Magnetic

variable {W D : Set Space} {y : SI.System W} {i : Fin 4}
    {B : Space → Space} {k : Collar B} {ℓ : ℝ} {F : Space → Space}
    {h : Space → ℝ} {s : Gross.Tree.Kinetic.State}

variable {m : Mask k} {r P V : ℝ}
variable {U : Set Space} {R : Measure Book}

def shell (k : Collar B) (ℓ r : ℝ) := Dilation.back ℓ ⁻¹' k.strip (3*r)

theorem shell_meas (k : Collar B) (ℓ r : ℝ) : MeasurableSet (shell k ℓ r) :=
  (k.strip_measurable _).preimage
    (show Continuous (Dilation.back ℓ) by unfold Dilation.back; fun_prop).measurable

theorem detect (m : Mask k) (u : Window k i ℓ P r)
    (g : Gross.Tree.Kinetic.Process D y i R)
    (c : ∀ᵐ z ∂R, Cap k ℓ z P) (b : U ⊆ k.sheet) :
    ∀ᵐ z ∂R, z ∈ reaching U ℓ → ∃ t ∈ Icc (z first).1 (z last).1 ∩ I,
      (detector m ℓ i y).1 (travel z t) ≤ r^2 := by
  filter_upwards [c,g.histories] with z a d
  rintro ⟨t,j,p⟩
  have w (s : Stamp) : (z s).1 ∈ I := by
    rw [← d.2.1]
    exact (d.2.2.2.2.2.1 _ s.property).1
  exact ⟨t,⟨j,Icc_subset_Icc (w first).1 (w last).2 j⟩,
    at_contact m y u (b p) (a t j (b p).1)⟩

theorem localized_entries (m : Mask k) (u : Window k i ℓ P r)
    (g : Gross.Tree.Kinetic.Process D y i R)
    (c : ∀ᵐ s ∂Gross.Tree.Kinetic.incoming D y i 0 10, s ∈ zoneCap k ℓ P) :
    (Gross.Tree.Kinetic.incoming D y i 0 10).real
        {s | (detector m ℓ i y).1 s < 4*r^2} ≤ R.real (arriving (shell k ℓ r)) := by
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
  have a : (detector m ℓ i y).1 s < 4*r^2 := e
  exact (localized u (a.le.trans_eq (by ring : 4*r^2 = (2*r)^2)) j).1

end Magnetic

end Orbit
end Matched.Resolved
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
