/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphRelProductLimitDuring

/-! # Moment limits after time extension on a translated patch -/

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

variable {S C L : ℝ} {T : ℕ → ℝ} {c : ℕ → Space} {z : ℕ → ℕ}
    {F : Fin 6 → ℕ → Spacetime → Space → ℝ} {g : Fin 6 → Spacetime → Space → ℝ}
    {f : ℕ → ℝ → Total}

/-- Representatives on moving centers, extended by zero after each
individual endpoint. -/
def aligned (T : ℕ → ℝ) (F : Fin 6 → ℕ → Spacetime → Space → ℝ)
    (c : ℕ → Space) (z : ℕ → ℕ) :=
  centered (fun i n => during (T n) (F i n)) c z

/-- At each interior time, all sufficiently late pulses are still active.
This applies without a monotonicity assumption on the endpoints. -/
theorem eventually_inside (reach : ∀ d < S, ∀ᶠ n in atTop, d ≤ T n)
    (hz : StrictMono z) {t : ℝ} (d : t ∈ Ioo 0 S) :
    ∀ᶠ n in atTop, t ∈ Ioo 0 (T (z n)) := by
  obtain ⟨r,v,w⟩ := exists_between d.2
  exact (hz.tendsto_atTop.eventually (reach r w)).mono fun _ y => ⟨d.1,v.trans_le y⟩

/-- Alignment does not affect a sample taken before the corresponding
terminal time. -/
theorem aligned_eq {x : Spacetime} {n : ℕ} (v : x.fst ∈ Ioo 0 (T (z n))) (i : Fin 6) :
    aligned T F c z i n x = centered F c z i n x := by
  have a : Mild.Pulse.move (c (z n)) x ∈ Mild.Pulse.slab (T (z n)) := by
    simpa [Mild.Pulse.slab,Mild.Pulse.move,Mild.Pulse.offset] using v
  exact during_eq a

/-- The simultaneous limit for all momentum tests supplied by the pulse
exhaustion still holds after the temporal extension. -/
theorem aligned_tests (reach : ∀ d < S, ∀ᶠ n in atTop, d ≤ T n)
    (hz : StrictMono z) (a : ∀ᵐ x ∂volume.restrict (Mild.Pulse.slab S),
      Mild.Pulse.TestsAt L (centered F c z) g x) :
    ∀ᵐ x ∂volume.restrict (Mild.Pulse.slab S), Mild.Pulse.TestsAt L (aligned T F c z) g x := by
  have k : MeasurableSet (Mild.Pulse.slab S) :=
    measurableSet_Ioo.preimage (WithLp.continuous_fst 2 ℝ Space).measurable
  filter_upwards [a,ae_restrict_mem k] with x b d
  intro i φ h
  refine (b i φ h).congr' ?_
  filter_upwards [eventually_inside reach hz (t := x.fst) d] with n e
  rw [average,average,aligned_eq (x := x) e]

/-- Identification with the actual pulse whenever the sample is in the
open time interval of the indexed pulse. -/
theorem aligned_cell
    (ri : ∀ i n, Mild.Pulse.Represents (T n) i (f n) (Function.uncurry (F i n)))
    (cap : ∀ n t, t ∈ Icc 0 (T n) →
      ∀ᵐ y ∂Flight.Species.ν, y.2.2 ∉ closedBall 0 L → f n t y = 0)
    (c : ℕ → Space) (z : ℕ → ℕ) (n : ℕ) :
    ∀ᵐ t ∂volume, ∀ᵐ x : Space, t ∈ Ioo 0 (T (z n)) →
      familyOf L (aligned T F c z) n (WithLp.toLp 2 (t,x)) =
        atPoint (f (z n) t) (x + c (z n)) := by
  have d := translated_pulse_cell (fun i => ri i (z n)) (cap (z n)) (c (z n))
  filter_upwards [(ae_restrict_iff' measurableSet_Ioc).mp d] with t l
  by_cases h : t ∈ Ioo 0 (T (z n))
  · filter_upwards [l (Ioo_subset_Ioc_self h)] with x k _
    unfold familyOf cellsOf
    simp_rw [aligned_eq (x := WithLp.toLp 2 (t,x)) (n := n) (T := T) (z := z) h]
    exact k
  exact ae_of_all _ fun _ y => (h y).elim

end Reaction

end Local

end Kernel

end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel
