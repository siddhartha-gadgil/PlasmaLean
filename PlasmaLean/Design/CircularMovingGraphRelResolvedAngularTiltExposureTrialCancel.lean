/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedAngularTiltExposureTrialElectric

/-! # A vanishing current under the first-harmonic residual -/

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

theorem cancel {w f : Space → ℝ} {g : Species.Momentum → ℝ}
    (q L : ℝ) (m : MemLp g 2 Species.μ)
    (a : ContDiff ℝ 2 f) (b : Continuous w) (j : IsRadialWeight w)
    (e : ∀ p, g (1,p) = w p * (Bath.AngleTest.lap f p + 2 * f p))
    (o : ∀ i, i ≠ 1 → ∀ p, g (i,p) = 0) :
    (∫ p, g p • cutoffWeight q L p ∂Species.μ) = 0 := by
  have i := (section_bound q L m).1
  rw [integral_prod _ i,integral_count,Finset.sum_eq_single 1]
  · apply ext_inner_left ℝ
    intro Y
    rw [← integral_inner (Measure.ae_count_iff.mp i.prod_right_ae 1),inner_zero_right]
    let W (p : Space) := w p * charges q 1 * (Collision.H (masses 1) p)⁻¹
    have mw : Continuous W := by
      refine (b.mul continuous_const).mul (Continuous.inv₀ ?_ ?_)
      · unfold Collision.H
        fun_prop
      · exact fun p => (Collision.H_pos (masses_pos _) p).ne'
    have r : IsRadialWeight W := fun l p => by simp [W,Collision.H,j l]
    refine Eq.trans ?_ (continuous_dipole L (electricMap.adjoint Y) mw r a)
    rw [← integral_indicator measurableSet_closedBall]
    apply integral_congr_ae
    filter_upwards with p
    by_cases h : p ∈ closedBall (0:Space) L
    · simp only [indicator_of_mem h,e,cutoffWeight,
        indicator_of_mem (show ((1:Fin 6),p) ∈ CapLocal.slab L from ⟨mem_univ _,h⟩),
        real_inner_smul_right,weight_inner,W]
      ring
    simp only [indicator_of_notMem h,cutoffWeight,indicator_of_notMem
      (show ((1:Fin 6),p) ∉ CapLocal.slab L from fun u => h u.2),smul_zero,inner_zero_right]
  · intro j _ y
    simp only [o j y, zero_smul, integral_zero]
  simp

end Dipole

end Exposure
end Onset
end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
