/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedPassageRiceWindowZone

/-! # Scale-independent bounds for the observation weight and the integrated drift -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
open Fields MeasureTheory Set Filter Topology Metric
open Bath.Burn Bath.Burn.Rel
open scoped NNReal ENNReal ContDiff RealInnerProductSpace
open Layer Flight.Species Kernel
namespace Matched.Resolved
open Rel.Mild Mild.Pulse.Spatial Cuts
open Gross.Tree.Kinetic
open Gross Gross.Tree Transition
open scoped Classical Interval
open Bath.Burn.Retain

namespace Orbit.Magnetic.Passage

variable {W D U : Set Space} {y : SI.System W} {i : Fin 4} {P : Measure Book}
    {u v : Jet Phase} {z : Book} {g : Phase → ℝ} {h χ : Space → ℝ} {C : ℝ}
open Resolved.Maximal


variable {B : Space → Space} {k : Collar B} {m : Mask k} {r : Patch k U}
    {ℓ V t a M L : ℝ} {s : Phase}

open Rapid
namespace IntervalTest
variable {Δ : ℝ}
theorem signal_bound (r : Patch k U) (c : Smooth k)
    (z : IsCompact (closure k.Ω)) (i : Fin 4) {V : ℝ} (p : 0 ≤ V) :
    ∃ L > (0:ℝ), ∀ {W : Set Space} (y : SI.System W) {ℓ : ℝ}, 1 ≤ ℓ → Aligned k y ℓ →
      ∀ t Δ : ℝ, Scale t Δ → (∀ s, frequency y i s = t / ‖s.2.2‖^3) →
      ∀ s ∈ zoneCap k ℓ V, |(signal r y i ℓ t Δ).1 s| ≤ L ∧
        |(signal r y i ℓ t Δ).2.1 s| ≤ L / Δ := by
  obtain ⟨C,b⟩ := Rapid.bounds r.m c z
  obtain ⟨M,_,h⟩ := patch_deriv r
  let A := 1 + Rapid.displacement C V
  let G := movePrice C V i + Rapid.displacement C V * (SI.light*C)
  have d : 0 < A := by
    have := light_pos
    have := b.positive
    unfold A Rapid.displacement
    positivity
  have w := d.trans_le (le_max_left A (G+A*M))
  refine ⟨_,w,?_⟩
  intro W y ℓ l f t Δ q e s j
  by_cases x : ℓ⁻¹ • s.2.1 ∈ tsupport r.η
  · have a := r.support x
    have u := k.strip_subset (half_lt_self k.positive) a
    have d := q.protected_value b c f l a (j u) (e s)
    exact q.gate (show atScale r.η ℓ s.2.1 ∈ Icc (0:ℝ) 1 from r.range _)
      (h ℓ l _ x i _) d.1 d.2
  obtain ⟨u,a⟩ := signal_local (y:=y) (i:=i) (ℓ:=ℓ) (t:=t) (Δ:=Δ) r s x
  rw [u,a,abs_zero]
  exact ⟨w.le,(div_pos w q.pos).le⟩

end IntervalTest
end Orbit.Magnetic.Passage
end Matched.Resolved
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
