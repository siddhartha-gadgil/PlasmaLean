/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedAngularTiltExposureData

/-! # Bounded maps from the phase density to its current -/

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


variable {f g : Species.Phase → ℝ} {q : ℝ}

theorem pack_ae (m : MemLp f 2 Species.ν) : ⇑(pack f) =ᵐ[Species.ν] f := by
  rw [pack, dite_eq_left m]
  exact m.coeFn_toLp

theorem read_congr (q L : ℝ) (m : MemLp f 2 Species.ν) (h : f =ᵐ[Species.ν] g) :
    toCurrent q L f = toCurrent q L g := by
  refine Lp.ext ((toCurrent_eq _ _ m).trans (EventuallyEq.trans ?_
    (toCurrent_eq _ _ (m.ae_eq h)).symm))
  filter_upwards [Measure.ae_ae_of_ae_prod h] with z e
  unfold currentPart
  apply integral_congr_ae
  filter_upwards [e] with y k
  rw [k]

theorem read_mul (q L a : ℝ) (m : MemLp f 2 Species.ν) :
    toCurrent q L (a • f) = a • toCurrent q L f := by
  refine Lp.ext ((toCurrent_eq _ _ (m.const_smul a)).trans (EventuallyEq.trans ?_
    (Lp.coeFn_smul ..).symm))
  filter_upwards [toCurrent_eq q L m] with z e
  simp only [Pi.smul_apply,e,currentPart,smul_eq_mul,mul_smul,integral_smul]

def currentLinear (q L : ℝ) : PhaseHilbert →ₗ[ℝ] MaxwellGroup.State where
  toFun X := toCurrent q L (⇑X)
  map_add' X Y := by
    rw [← read_congr q L ((Lp.memLp X).add (Lp.memLp Y)) (Lp.coeFn_add X Y).symm,
      subtract q L ((Lp.memLp X).add (Lp.memLp Y)) (Lp.memLp Y),add_sub_cancel_right,add_comm]
  map_smul' a X := by
    rw [← read_congr q L ((Lp.memLp X).const_smul a) (Lp.coeFn_smul a X).symm,read_mul q L a
      (Lp.memLp X)]
    rfl

def current (q L : ℝ) : PhaseHilbert →L[ℝ] MaxwellGroup.State :=
  (currentLinear q L).mkContinuous (Real.sqrt (flowCost (charges q) L)) fun X => by
    rw [mul_comm,Lp.norm_def]
    exact current_cost q L (self_bound (Lp.memLp X))

theorem current_pack (q L : ℝ) (m : MemLp f 2 Species.ν) :
    current q L (pack f) = toCurrent q L f :=
  read_congr q L (Lp.memLp _) (pack_ae m)


end Exposure
end Onset

end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
