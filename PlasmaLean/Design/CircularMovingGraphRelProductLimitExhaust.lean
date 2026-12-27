/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphRelProductLimitSlab

/-! # Patching kinetic limits and testing the spatial source -/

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

/-- Countably many local observations on a single subsequence patch
into one space-time limit. This statement imposes no extra uniformity
as the patch grows. -/
theorem RegionalLimit.exhaust {A : ℕ → Set Spacetime}
    (a : ∀ j, RegionalLimit (volume.restrict (A j)) P s R U u) (k : K ⊆ ⋃ j, A j) :
    RegionalLimit (volume.restrict K) P s R U u := by
  have d := Measure.restrict_mono k (le_refl (volume : Measure Spacetime))
  exact ⟨fun n => (AEStronglyMeasurable.iUnion fun j => (a j).seq n).mono_measure d,
    (AEStronglyMeasurable.iUnion fun j => (a j).limit).mono_measure d,
    ae_mono d ((ae_restrict_iUnion_iff _ _).mpr fun j => (a j).cells)⟩

/-- In the weak source integral one may use the actual shifted spatial
operator with the common shift subtracted, prior to angular diffusion. -/
theorem RegionalLimit.spatial
    (h : RegionalLimit (volume.restrict K) P s R U u)
    (b : Calibrated) (p : 0 ≤ T) (m : MeasurableSet K) (k : K ⊆ Mild.Pulse.slab T)
    (e : ∀ n, ∀ᵐ t ∂volume.restrict (Ioc 0 T), ∀ᵐ x : Space,
      U n (WithLp.toLp 2 (t,x)) = atPoint (f n t) (x + c n))
    (fk : volume K < ⊤) (d : LabTest (volume.restrict K) ψ)
    {q : Fin 6 → ℝ} {H M N Q : ℕ → ℝ}
    (a : ∀ n, Mild.Source q (H n) (P.loss + Sensors.shift P) (M n) (N n) (Q n)
      (Mild.combined P (s.theta b) (s.gain b P)))
    (box : ∀ n t, t ∈ Icc 0 T → Box s.v.M (f n t))
    (fuel : ∀ n t, t ∈ Icc 0 T → Capped fuels P.A (f n t)) :
    Tendsto (fun n => ∫ t in (0:ℝ)..T, ∫ x, patch K
      (fun v w => ∫ y, ((a n).spatial v (f n v) - (P.loss + Sensors.shift P) • f n v :
        Total) (w + c n,y) * ψ (WithLp.toLp 2 (v,w)) y ∂μ) t x)
      atTop (𝓝 (∫ z in K, ∫ y, s.law b P (u z) y * ψ z y ∂μ)) := by
  have : IsFiniteMeasure (volume.restrict K) := ⟨by simpa using fk⟩
  apply (h.law b d).patch_limit p m k
  intro n
  filter_upwards [e n,ae_restrict_mem measurableSet_Ioc] with t j l
  have g := Ioc_subset_Icc_self l
  have v := spatial_law (a n) t (box n t g) (fuel n t g)
  filter_upwards [j,(measurePreserving_add_right volume (c n)).quasiMeasurePreserving.ae v]
    with x w i
  rw [w]
  apply integral_congr_ae
  filter_upwards [i] with y u
  rw [u]

end Reaction

end Local

end Kernel

end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel
