/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedAngularTiltExposureTrialCorrect
public import PlasmaLean.Design.CircularMovingGraphRelResolvedAngularTiltExposureRatesOperators

/-! # Testing the first harmonic simultaneously on all species -/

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

namespace Rates
variable {a : Rates} {Y : ℝ → Species.Phase → ℝ} {r : ℝ}

open Dipole

theorem weight_slot (Y : Fiber) (q : ℝ) (i : Fin 6) (p : Space) :
    ⟪Y,Species.weight masses (charges q) (i,p)⟫ =
    charges q i * (Collision.H (masses i) p)⁻¹ *
      ⟪p,electricMap.adjoint Y⟫ := by
  rw [ContinuousLinearMap.adjoint_inner_right]
  change ⟪Y,charges q i • electricMap ((Collision.H (masses i) p)⁻¹ • p)⟫ = _
  rw [map_smul,real_inner_smul_right,real_inner_smul_right,real_inner_comm,mul_assoc]

theorem cancel {w : Fin 6 → Space → ℝ} {f : Species.Phase → ℝ}
    (q L : ℝ) (m : MemLp f 2 Species.ν) (a : Profile X) (t : ℝ)
    (b : ∀ n, Continuous (w n)) (j : ∀ n, IsRadialWeight (w n))
    (e : ∀ x n p, f (x,n,p) = w n p * (Bath.AngleTest.lap
      (fun u => X t (x,n,u)) p + 2 * X t (x,n,p))) :
    current q L (pack f) = 0 := by
  rw [current_pack q L m]
  refine Lp.ext ((toCurrent_eq _ _ m).trans (EventuallyEq.trans ?_
      (Lp.coeFn_zero _ _ _).symm))
  filter_upwards [sections m] with x h
  have i := (section_bound q L h).1
  change (∫ p, f (x,p) • cutoffWeight q L p ∂Species.μ) = 0
  rw [integral_prod _ i,integral_count]
  refine Finset.sum_eq_zero ?_
  intro n _
  · apply ext_inner_left ℝ
    intro Y
    rw [← integral_inner (Measure.ae_count_iff.mp i.prod_right_ae n),inner_zero_right]
    let W (p : Space) := w n p * charges q n * (Collision.H (masses n) p)⁻¹
    have mw : Continuous W := by
      refine ((b n).mul continuous_const).mul (Continuous.inv₀ ?_ ?_)
      · unfold Collision.H
        fun_prop
      · exact fun p => (Collision.H_pos (masses_pos _) p).ne'
    have r : IsRadialWeight W := fun l p => by simp [W,Collision.H,j n l]
    refine Eq.trans ?_ (continuous_dipole L (electricMap.adjoint Y) mw r (a.fiber t x n))
    rw [← integral_indicator measurableSet_closedBall]
    apply integral_congr_ae
    filter_upwards with p
    by_cases h : p ∈ closedBall (0:Space) L
    · simp only [indicator_of_mem h,e x,cutoffWeight,
        indicator_of_mem (show (n,p) ∈ CapLocal.slab L from ⟨mem_univ _,h⟩),
        real_inner_smul_right,weight_slot,W]
      ring
    simp only [indicator_of_notMem h,cutoffWeight,indicator_of_notMem
      (show (n,p) ∉ CapLocal.slab L from fun u => h u.2),smul_zero,inner_zero_right]

end Rates

end Exposure
end Onset
end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
