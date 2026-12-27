/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphRelProductLimitVector

/-! # Actual Maxwell currents on translated momentum patches -/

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

/-- Gather the integral formula for the actual global current and the
corresponding L¹ fiber under a spatial translation. -/
theorem translated_current (m q : Fin 6 → ℝ) (pm : ∀ i, 0 < m i) (w : Total) (d : Space) :
    ∀ᵐ x : Space, Flight.Species.current m q pm w (d+x) =
      ∫ y, atPoint w (x+d) y • Flight.Species.weight m q y ∂μ := by
  have p := (measurePreserving_add_right volume d).quasiMeasurePreserving
  filter_upwards [p.ae (Flight.Species.current_eq m q pm w),p.ae (RelFiber.curry_ae ENNReal.one_ne_top w)]
    with x a l
  rw [add_comm d x,a]
  apply integral_congr_ae
  filter_upwards [l] with y e
  rw [atPoint,e]

/-- A single a.e. set in the space-time patch pulls back to iterated
a.e. time and space statements, with no joint choice of time slices. -/
theorem patch_ae {H : Spacetime → Prop} (mk : MeasurableSet K)
    (h : ∀ᵐ z ∂volume.restrict K, H z) (T : ℝ) :
    ∀ᵐ t ∂volume.restrict (Ioc 0 T), ∀ᵐ x : Space,
      WithLp.toLp 2 (t,x) ∈ K → H (WithLp.toLp 2 (t,x)) := by
  have a := (WithLp.volume_preserving_toLp ℝ Space).quasiMeasurePreserving.ae
    ((ae_restrict_iff' mk).mp h)
  rw [Measure.volume_eq_prod] at a
  exact ae_restrict_of_ae (Measure.ae_ae_of_ae_prod a)

/-- The actual Maxwell current converges on the same translated patch
and the same subsequence as the full controlled source. -/
theorem RegionalLimit.pulse_current (h : RegionalLimit (volume.restrict K) P s R U u)
    (m q : Fin 6 → ℝ) (pm : ∀ i, 0 < m i) (mk : MeasurableSet K)
    (e : ∀ n, ∀ᵐ t ∂volume.restrict (Ioc 0 T), ∀ᵐ x : Space,
      U n (WithLp.toLp 2 (t,x)) = atPoint (f n t) (x + c n)) :
    ∀ᵐ t ∂volume.restrict (Ioc 0 T), ∀ᵐ x : Space, WithLp.toLp 2 (t,x) ∈ K →
      Tendsto (fun n => Flight.Species.current m q pm (f n t) (c n + x)) atTop
        (𝓝 (∫ y, u (WithLp.toLp 2 (t,x)) y • Flight.Species.weight m q y ∂μ)) := by
  filter_upwards [patch_ae mk h.cells T,ae_all_iff.mpr e] with t a d
  filter_upwards [a,ae_all_iff.mpr d,ae_all_iff.mpr
    (fun n => translated_current m q pm (f n t) (c n))] with x l v j k
  simp_rw [j,← v]
  exact (l k).current m q pm

end Reaction

end Local

end Kernel

end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel
