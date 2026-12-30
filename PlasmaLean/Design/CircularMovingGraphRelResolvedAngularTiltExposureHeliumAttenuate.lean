/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedAngularTiltExposureHeliumMultiply
public import PlasmaLean.Design.CircularMovingGraphRelResolvedAngularTiltExposureHeliumSignal

/-! # Identify the newborn helium attenuation on the limiting angular path -/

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

namespace Helium

open Rel.Transfer Rel.Kernel.Local.Reaction

theorem kernel_mask (s : ℝ) (h : 0 ≤ s) :
    Mask (fun y => pick 1 y * Real.exp (-(dipole y)*s)) 1 := by
  refine ⟨unit_mask.meas.mul ((dipole_mask.meas.neg.mul measurable_const).exp),?_⟩
  intro y
  rw [abs_mul,abs_of_pos (Real.exp_pos _)]
  exact (mul_le_of_le_one_right (abs_nonneg _) (Real.exp_le_one_iff.mpr
    (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (freq_pos _).le) h))).trans (unit_mask.bd _)

theorem attenuate (a : Rates) (d : BalancedPulse b W S w Λ L F hi rate)
    (k : a.k 4 = 1) (p : 0 ≤ s) :
    a.restFast (chargeUnit ε) L s (source d 0) =
      read (chargeUnit ε) L (fun y => pick 1 y * Real.exp (-(dipole y)*s)) (source d 0) := by
  let X := source d 0
  rw [a.restFast_eq _ _ p]
  apply Lp.ext
  filter_upwards [toCurrent_eq (chargeUnit ε) L ((a.rest_rate_mask L p).mem X),
    toCurrent_eq (chargeUnit ε) L ((kernel_mask s p).mem X),ash d,shell d] with z j e g h
  rw [read,read,j,e,currentPart,currentPart]
  apply integral_congr_ae
  filter_upwards [g,Measure.quasiMeasurePreserving_snd.ae h] with m n l
  rcases m with ⟨i,b⟩
  fin_cases i
  · simp [Rates.restRateMask,Rates.rateMask,pick,a.d]
  · simp [Rates.restRateMask,pick]
  · simp [Rates.restRateMask,Rates.rateMask,pick,a.e]
  · erw [show X (z,3,b) = 0 from n rfl,mul_zero,mul_zero]
  · by_cases o : X (z,4,b) = 0
    · erw [o,mul_zero,mul_zero]
    obtain ⟨u,v⟩ := l o
    obtain ⟨t,w⟩ := freq_exact u
    simp [Rates.restRateMask,Rates.rateMask,pick,k,dipole,w,t,v]
  · erw [neutron _ _ b,smul_zero,smul_zero]


end Helium

end Exposure

end Onset
end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
