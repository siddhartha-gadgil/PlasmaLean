/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedAngularTiltExposureTrialRotation
public import PlasmaLean.Design.CircularMovingGraphRelColumnHarmonic

/-! # Angular transfer to the first harmonic under bounded radial weights -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
open Fields MeasureTheory Set Filter Topology Metric
open Bath.Burn Bath.Burn.Rel
open scoped NNReal ENNReal ContDiff RealInnerProductSpace

open Layer
namespace Matched

open PhaseData CoilControl CoilControl.SmoothBoundary CurvedFace Dilute.FirstFlux
open Fields.QSRank Vacuum RelBackground
open scoped Classical

namespace Resolved
open Kernel Flight Flight.Species Rel.Mild MaxwellGroup
open Rel.Kernel.Local.Reaction (Parameters Activation)
open Rel.Transfer (Sensors)
open Rel.Transfer.Sensors (shift)
open scoped Interval
open Mollifier Mollifier.Residual

variable {τ β c ε T M K₀ w Λ L F : ℝ} {v : Device τ β}
    {x : Zone v.a c 1} {e : ℝ} {rate : Fin 6 → ℝ → ℝ}
    {S : ℝ → Ray.MatrixField} {u : Traces v} {J : Gaps u}
    {W : Set Space} {hi : Rel.Collision.A+7000 ≤ F}


open Pulse MaxwellGroup RelJump
open Pulse.Spatial Cuts
variable {α : Fin 6 → ℝ} {b : Family J x (chargeUnit ε) M 10}


variable {d : BalancedPulse b W S w Λ L F hi rate} {C₀ K : ℝ} {D : Set Space}
  {y : Zone v.a c 0.9} {z : ℝ → Space → Cell}
open WaveZone MaxwellGroup.Kirchhoff Discrepancy.Exterior

variable {A B V : MaxwellGroup.State} {I : ℝ → MaxwellGroup.State} {s t δ : ℝ}

namespace Onset
open Angular

variable {dc : BalancedPulse b W S w Λ L F hi (fun i z => α i/z^3)}


namespace Exposure


variable {X : ℝ → Species.Phase → ℝ}

namespace Dipole

open Bath.AngleTest
variable {f g w : Space → ℝ} {ρ : Measure Space} {Y R : ℝ}

theorem green [IsFiniteMeasure ρ] (spherical : Spherical ρ)
    (bound : ∀ᵐ p ∂ρ, ‖p‖ ≤ R) (mw : Measurable w) (rad : IsRadialWeight w)
    (bw : ∀ p, ‖w p‖ ≤ Y) (a : ContDiff ℝ 2 f) (b : ContDiff ℝ 2 g) :
    (∫ p, w p * (f p * Bath.AngleTest.lap g p - g p * Bath.AngleTest.lap f p) ∂ρ) = 0 := by
  have j (i : Fin 3) := spherical.generator bound mw rad bw (wronskian_cont a b i) i
    (variation_cont a b i) (wronskian_deriv a b i)
  have k (p : Space) : w p * (f p * Bath.AngleTest.lap g p - g p * Bath.AngleTest.lap f p) =
      ∑ i, w p * variation f g i p 0 := by
    simp only [variation,Bath.AngleTest.lap,Finset.mul_sum,← Finset.sum_sub_distrib,
      mul_sub,curve,Function.comp_apply,Kernel.orbit_zero]
  simp_rw [k]
  rw [integral_finsetSum _ (fun i _ => (j i).1)]
  exact Finset.sum_eq_zero fun i _ => (j i).2

theorem sphere (L : ℝ) : Spherical (volume.restrict (closedBall (0:Space) L)) := by
  intro e
  have h := e.measurePreserving.restrict_preimage
    (measurableSet_closedBall (x:=(0:Space)) (ε:=L))
  rw [show e ⁻¹' closedBall (0:Space) L = closedBall (0:Space) L by
    ext p; simp only [mem_preimage,mem_closedBall_zero_iff,e.norm_map] ] at h
  exact h

open Column.Change

theorem dipole (L : ℝ) (E : Space) (mw : Measurable w) (rad : IsRadialWeight w)
    (bw : ∀ p, ‖w p‖ ≤ Y) (a : ContDiff ℝ 2 f) :
    (∫ p in closedBall (0:Space) L, w p * ⟪p,E⟫ *
      (Bath.AngleTest.lap f p + 2 * f p)) = 0 := by
  have b : ∀ᵐ p ∂volume.restrict (closedBall (0:Space) L), ‖p‖ ≤ L :=
    (ae_restrict_mem measurableSet_closedBall).mono fun _ h => mem_closedBall_zero_iff.mp h
  let : IsFiniteMeasure (volume.restrict (closedBall (0:Space) L)) :=
    isFiniteMeasure_restrict.mpr (measure_closedBall_lt_top ..).ne
  refine Eq.trans ?_ (green (sphere L) b mw rad bw
    ((Harmonic.linear_smooth E).of_le (by simp)) a)
  exact integral_congr_ae (ae_of_all _ fun p => by simp only [Harmonic.linear_lap,Harmonic.linear]; ring)

end Dipole

end Exposure
end Onset
end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
