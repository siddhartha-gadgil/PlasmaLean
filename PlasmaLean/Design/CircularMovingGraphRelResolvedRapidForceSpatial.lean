/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedRapidForceCost
public import PlasmaLean.Design.CircularMovingGraphRelResolvedVariableSpatial

/-! # Rapid occupation tests with only a twice differentiable height -/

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

variable {m : Mask k} {C : ℝ} {R : Measure Book}

theorem moving_detect (b₀ : Bounds m C) (b : Band k i C P ℓ t r)
    (g : Gross.Tree.Kinetic.Process D y i R)
    (c : ∀ᵐ z ∂R, Cap k ℓ z P) (f : U ⊆ k.sheet) :
    ∀ᵐ z ∂R, z ∈ reaching U ℓ → ∃ a₀ ∈ Icc (z first).1 (z last).1 ∩ I,
      (sensor m ℓ i t y).1 (travel z a₀) ≤ r^2 := by
  filter_upwards [c,g.histories] with z a d
  rintro ⟨t,j,p⟩
  have w (s : Stamp) : (z s).1 ∈ I := by
    rw [← d.2.1]
    exact (d.2.2.2.2.2.1 _ s.property).1
  exact ⟨t,⟨j,Icc_subset_Icc (w first).1 (w last).2 j⟩,
    at_zero b₀ b (f p) (a t j (f p).1)⟩

theorem moving_entries (b₀ : Bounds m C) (b : Band k i C P ℓ t r)
    (g : Gross.Tree.Kinetic.Process D y i R)
    (c : ∀ᵐ s ∂Gross.Tree.Kinetic.incoming D y i 0 10, s ∈ zoneCap k ℓ P) :
    (Gross.Tree.Kinetic.incoming D y i 0 10).real
        {s | (sensor m ℓ i t y).1 s < 4*r^2} ≤ R.real (arriving (shell k ℓ r)) := by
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
  have a : (sensor m ℓ i t y).1 s < 4*r^2 := e
  exact (inside b₀ b (a.le.trans_eq (by ring : 4*r^2 = (2*r)^2)) j).1



variable (m : Mask k) (ℓ : ℝ) (i : Fin 4) (t : ℝ) (y : SI.System W)

theorem wide_height (c : C2 k) (q : 0 < t) :
    test m ℓ i t y ∈ Maximal.Spatial.wide y i := by
  have d : ContDiff ℝ 1 (fun x : Space => ℓ⁻¹ • x) := contDiff_id.const_smul _
  exact (Maximal.Spatial.wide y i).add_mem (Maximal.Spatial.scalar_mem y i (((height_two m c).of_le (by norm_num : (1:WithTop ℕ∞) ≤ 2)).comp d))
    ((Maximal.Spatial.closed y i).mul _ (Maximal.Spatial.includes (radial_mem y i q)) _
      (Maximal.Spatial.moment_mem y i (vector_one m c ℓ)))

theorem wide_sensor (c : C2 k) (q : 0 < t) :
    sensor m ℓ i t y ∈ Maximal.Spatial.wide y i := by
  have a := wide_height m ℓ i t y c q
  refine (Maximal.Spatial.wide y i).add_mem ((Maximal.Spatial.closed y i).mul _ a _ a) (Maximal.Spatial.scalar_mem y i ?_)
  have h : ContDiff ℝ 1 m.η := m.smooth.of_le (by simp)
  unfold guard
  fun_prop

end Magnetic.Rapid
end Orbit
end Matched.Resolved
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
