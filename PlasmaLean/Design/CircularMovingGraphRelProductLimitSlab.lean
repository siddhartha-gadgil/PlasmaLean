/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphRelProductLimitRun

/-! # Current convergence on an exhausted open slab -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel

open MeasureTheory Set PlasmaLean.Contract
open scoped NNReal

open Fields Real
open scoped RealInnerProductSpace

namespace Kernel

open Filter Topology Metric
open scoped ContDiff

namespace Local

namespace Reaction

open Flight.Species Rel.Transfer Mild
open PlasmaLean.Circular.Construction.Flow.Persist.Burn
open scoped ENNReal

open Average (Spacetime)

variable {T R : ℝ} {K : Set Spacetime} {s : Sensors} {P : Parameters}
    {U : ℕ → Spacetime → Mild.Cell} {u : Spacetime → Mild.Cell} {f : ℕ → ℝ → Total}
    {ψ : Spacetime → Flight.Species.Momentum → ℝ} {c : ℕ → Space}

namespace RegionalLimit

/-- A common subsequence on the open time slab has all its local
properties on each finite patch, without a further extraction. -/
theorem subset (h : RegionalLimit (volume.restrict (Mild.Pulse.slab T)) P s R U u)
    (k : K ⊆ Mild.Pulse.slab T) : RegionalLimit (volume.restrict K) P s R U u := by
  have d := Measure.restrict_mono k (le_refl (volume : Measure Spacetime))
  exact ⟨fun n => (h.seq n).mono_measure d,h.limit.mono_measure d,ae_mono d h.cells⟩

/-- Almost-everywhere convergence of the actual translated Maxwell
current on a full prefix. Neither the right endpoint nor the edges
of a countable exhaustion require an exceptional time hypothesis. -/
theorem slab_current (h : RegionalLimit (volume.restrict (Mild.Pulse.slab T)) P s R U u)
    (m q : Fin 6 → ℝ) (pm : ∀ i, 0 < m i)
    (e : ∀ n, ∀ᵐ t ∂volume.restrict (Ioc 0 T), ∀ᵐ x : Space,
      U n (WithLp.toLp 2 (t,x)) = atPoint (f n t) (x + c n)) :
    ∀ᵐ t ∂volume.restrict (Ioc 0 T), ∀ᵐ x : Space,
      Tendsto (fun n => Flight.Species.current m q pm (f n t) (c n + x)) atTop
        (𝓝 (∫ y, u (WithLp.toLp 2 (t,x)) y • Flight.Species.weight m q y ∂μ)) := by
  have mk : MeasurableSet (Mild.Pulse.slab T) :=
    measurableSet_Ioo.preimage (WithLp.continuous_fst 2 ℝ Space).measurable
  have a : ∀ᵐ t ∂volume, t ≠ T := by
    rw [ae_iff]
    simpa only [not_not,ofPred_eq_eq_singleton] using measure_singleton (μ := volume) T
  filter_upwards [h.pulse_current m q pm mk e,ae_restrict_mem measurableSet_Ioc,
    ae_restrict_of_ae a] with t j l z
  filter_upwards [j] with x d
  exact d ⟨l.1,lt_of_le_of_ne l.2 z⟩

end RegionalLimit

end Reaction

end Local

end Kernel

end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel
