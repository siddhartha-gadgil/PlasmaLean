/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedRelaxationDrag

/-! # Single-species current as a weighted integral of drag -/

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


variable {a : Preparation} {Z : Zone a c 1} {q R G : ℝ} {Ω : Set Space} {Y : Data}
  (l : SpatialLaunch Z q R G K Ω Y)
  {i : Fin 6}

namespace Relaxation

def restore (f : ℝ → ℝ) (r : ℝ) := f r * r^3 / 2

def weightedKernel (Z : Zone a c 1) (q : ℝ) (Y : Data) (i : Fin 6)
    (f : ℝ → ℝ) (z p : Space) :=
  restore f ‖p‖ • (-rateKernel Z q Y (unitRate i) z (i,p))

variable {f : ℝ → ℝ}

include l

theorem radial_eq (z p : Space) :
    radial Z q Y i f (z,i,p) • cutoffWeight q R (i,p) =
      weightedKernel Z q Y i f z p := by
  rw [radial_cut l]
  by_cases h : p = 0
  · simp [h,weightedKernel,restore,Species.weight,Average.V,Species.electric]
  simp only [radial,weightedKernel,restore,rateKernel,unitRate,ite_true,
    ← neg_smul,smul_smul]
  congr 1
  have j := norm_ne_zero_iff.mpr h
  field_simp

theorem radial_slice (m : MemLp (radial Z q Y i f) 2 Species.ν) :
    ∀ᵐ z, Integrable (weightedKernel Z q Y i f z) ∧
      toCurrent q R (radial Z q Y i f) z = ∫ p, weightedKernel Z q Y i f z p := by
  filter_upwards [toCurrent_eq q R m,sections m] with z e a
  have b := (section_bound q R a).1
  refine ⟨?_,?_⟩
  · refine (Measure.ae_count_iff.mp b.prod_right_ae i).congr ?_
    exact Eventually.of_forall fun p => radial_eq l z p
  rw [e,currentPart,integral_prod _ b,integral_count,Finset.sum_eq_single_of_mem i
    (Finset.mem_univ i)]
  · exact integral_congr_ae (Eventually.of_forall fun p => radial_eq l z p)
  intro j _ h
  simp [radial,unitRate,h]

end Relaxation

end Onset
end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
