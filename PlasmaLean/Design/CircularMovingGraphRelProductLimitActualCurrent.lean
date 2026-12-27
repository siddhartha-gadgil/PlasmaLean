/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphRelProductLimitThroughout

/-! # Translated current convergence up to the limiting time -/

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
    {s : Sensors} {P : Parameters}

/-- At almost every interior time and position the translated Maxwell
current converges on the original subsequence. The sampled paths may have
different endpoints approaching the limiting time from below. -/
theorem RegionalLimit.aligned_current
    (h : RegionalLimit (volume.restrict (Mild.Pulse.slab S)) P s L
      (familyOf L (aligned T F c z)) (cellsOf L g))
    (m q : Fin 6 → ℝ) (pm : ∀ i, 0 < m i)
    (reach : ∀ d < S, ∀ᶠ n in atTop, d ≤ T n) (hz : StrictMono z)
    (ri : ∀ i n, Mild.Pulse.Represents (T n) i (f n) (Function.uncurry (F i n)))
    (cap : ∀ n t, t ∈ Icc 0 (T n) →
      ∀ᵐ y ∂Flight.Species.ν, y.2.2 ∉ closedBall 0 L → f n t y = 0) :
    ∀ᵐ t ∂volume.restrict (Ioc 0 S), ∀ᵐ x : Space,
      Tendsto (fun n => Flight.Species.current m q pm (f (z n) t) (c (z n) + x)) atTop
        (𝓝 (∫ y, cellsOf L g (WithLp.toLp 2 (t,x)) y • Flight.Species.weight m q y ∂μ)) := by
  have mk : MeasurableSet (Mild.Pulse.slab S) :=
    measurableSet_Ioo.preimage (WithLp.continuous_fst 2 ℝ Space).measurable
  have e := ae_all_iff.mpr (aligned_cell ri cap c z)
  have p : ∀ᵐ t ∂volume, t ≠ S := by simp [ae_iff]
  filter_upwards [patch_ae mk h.cells S,ae_restrict_mem measurableSet_Ioc,
    ae_restrict_of_ae p,ae_restrict_of_ae e] with t a l d k
  have b : t ∈ Ioo 0 S := ⟨l.1,lt_of_le_of_ne l.2 d⟩
  filter_upwards [a,ae_all_iff.mpr k,ae_all_iff.mpr
    (fun n => translated_current m q pm (f (z n) t) (c (z n)))] with x y g j
  refine ((y b).current m q pm).congr' ?_
  filter_upwards [eventually_inside reach hz b] with n w
  rw [j n,g n w]

end Reaction

end Local

end Kernel

end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel
