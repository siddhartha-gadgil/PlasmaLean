/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedAngularDCT

/-! # Strong angular convergence in the full six-species L² space -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
open Fields MeasureTheory Set Filter Topology Metric
open Bath.Burn Bath.Burn.Rel
open scoped NNReal ENNReal ContDiff RealInnerProductSpace

open Layer
namespace Matched

open Flight.Species Kernel
open RelJump
open scoped Classical
namespace Resolved.Angular

open Bath (Turn turn angularFactor angularStep turnLinear)

variable {f g : Space → ℝ} {k : Mode} {θ : ℝ} {p : Space}

variable {a : Preparation} {c q R C K : ℝ} {Ω : Set Space}
  {x : Zone a c 1} {D : Data}
  (l : SpatialLaunch x q R C K Ω D)

local notation "Phase₀" => Flight.Species.Phase
local notation "m₀" => Flight.Species.ν

variable {ν : Fin 6 → ℝ → ℝ}
  (m : ∀ i, Measurable (ν i)) (n : ∀ i, ∀ r : ℝ, 0 ≤ r → 0 ≤ ν i r)


section
include n

theorem angular_bound (x : Zone a c 1) (q : ℝ) (D : Data) {t : ℝ}
    (ht : 0 ≤ t) (z : Phase₀) : |angular x q D ν t z| ≤ envelope x q D z :=
  weighted_bound (w := fun k i r => Real.exp (-(level k*ν i r)*t)) x q D
    (fun k i r h => exp_decay (mul_nonneg (level_nonneg k) (n i r h)) ht) z
end

theorem regularized_bound (x : Zone a c 1) (q : ℝ) (D : Data) (ν : Fin 6 → ℝ → ℝ)
    {γ t : ℝ} (p : 0 ≤ γ) (ht : 0 ≤ t) (z : Phase₀) :
    |regularized x q D ν γ t z| ≤ envelope x q D z :=
  weighted_bound (w := fun k i r => Real.exp (-rate k (ν i r) γ*t)) x q D
    (fun k _ _ _ => exp_decay (rate_nonneg k _ p) ht) z

include l m

theorem angular_measurable (t : ℝ) : Measurable (angular x q D ν t) :=
  weighted_measurable (w := fun k i r => Real.exp (-(level k*ν i r)*t)) l
    (fun k i => by have := m i; fun_prop)

theorem regularized_measurable (γ t : ℝ) : Measurable (regularized x q D ν γ t) :=
  weighted_measurable (w := fun k i r => Real.exp (-rate k (ν i r) γ*t)) l
    (fun k i => ((rate_measurable k (m i) γ).neg.mul measurable_const).exp)

theorem regularized_memLp (p : ℝ≥0∞) {γ t : ℝ} (s : 0 ≤ γ) (ht : 0 ≤ t) :
    MemLp (regularized x q D ν γ t) p m₀ :=
  (envelope_memLp l p).mono (regularized_measurable l m γ t).aestronglyMeasurable
    (Eventually.of_forall fun z => (regularized_bound x q D ν s ht z).trans (le_abs_self _))

include n

theorem angular_memLp (p : ℝ≥0∞) {t : ℝ} (ht : 0 ≤ t) :
    MemLp (angular x q D ν t) p m₀ :=
  (envelope_memLp l p).mono (angular_measurable l m t).aestronglyMeasurable
    (Eventually.of_forall fun z => (angular_bound n x q D ht z).trans (le_abs_self _))

theorem regularized_strong {t : ℝ} (ht : 0 ≤ t) :
    Tendsto (fun γ => eLpNorm (regularized x q D ν γ t - angular x q D ν t) 2 m₀)
      (𝓝[>] (0:ℝ)) (𝓝 0) := by
  refine strong_diff (envelope_memLp l 2)
    (Eventually.of_forall fun γ => (regularized_measurable l m γ t).aestronglyMeasurable)
    (angular_measurable l m t).aestronglyMeasurable ?_ (angular_bound n x q D ht)
    (regularized_limit x q D ν n t)
  filter_upwards [self_mem_nhdsWithin] with γ h
  exact regularized_bound x q D ν (le_of_lt h) ht

theorem angular_continuous {t : ℝ} (ht : 0 ≤ t) :
    Tendsto (fun s => eLpNorm (angular x q D ν s - angular x q D ν t) 2 m₀)
      (𝓝[Ici (0:ℝ)] t) (𝓝 0) := by
  refine strong_diff (envelope_memLp l 2)
    (Eventually.of_forall fun s => (angular_measurable l m s).aestronglyMeasurable)
    (angular_measurable l m t).aestronglyMeasurable ?_ (angular_bound n x q D ht) ?_
  · filter_upwards [self_mem_nhdsWithin] with s h
    exact angular_bound n x q D h
  · intro z
    unfold angular limitTrace evolve
    apply tendsto_finsetSum
    intro k _
    exact ((tendsto_const_nhds.mul (tendsto_id.mono_left nhdsWithin_le_nhds)).rexp).mul_const _

end Resolved.Angular

end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
