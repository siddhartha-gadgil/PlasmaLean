/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedAngularReading

/-! # Continuity in the observed polarization and the electric field -/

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

open LaunchStress

variable (d : BalancedPulse b W S w Λ L F hi rate)


namespace Sensor

variable (D : Set Space) (e : Space)



def probeFamily : Space →L[ℝ] MaxwellGroup.State →L[ℝ] Lp ℝ 2 (volume.restrict D) :=
  LinearMap.toContinuousLinearMap
    { toFun := probe D
      map_add' := by
        intro a b
        apply ContinuousLinearMap.ext
        intro A
        apply Lp.ext
        filter_upwards [probe_ae D (a+b) A,probe_ae D a A,probe_ae D b A,
          Lp.coeFn_add (probe D a A) (probe D b A)] with z m i j k
        change probe D (a+b) A z = (probe D a A + probe D b A) z
        rw [m,k,Pi.add_apply,i,j,inner_add_left]
      map_smul' := by
        intro t a
        apply ContinuousLinearMap.ext
        intro A
        apply Lp.ext
        filter_upwards [probe_ae D (t • a) A,probe_ae D a A,
          Lp.coeFn_smul t (probe D a A)] with z m i k
        change probe D (t • a) A z = (t • probe D a A) z
        rw [m,k,Pi.smul_apply,i,real_inner_smul_left,smul_eq_mul] }

theorem price_continuous :
    Continuous (fun p : Space × MaxwellGroup.State => price D p.1 p.2) := by
  have h : Continuous (fun p : Space × MaxwellGroup.State => probe D p.1 p.2) :=
    ((probeFamily D).continuous.comp continuous_fst).clm_apply continuous_snd
  exact (continuous_const.mul (h.norm.pow 2)).div_const _

theorem price_pos (n : probe D e A ≠ 0) : 0 < price D e A := by
  have j : 0 < pressureUnit * SI.light^3 := by norm_num [pressureUnit,Fusion.keV,SI.light]
  exact div_pos (mul_pos j (pow_pos (norm_pos_iff.mpr n) _)) (by norm_num)

end Sensor

end Onset
end Resolved

end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
