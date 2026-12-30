/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedAngularTiltExposureHeliumEnvelope
public import PlasmaLean.Design.CircularMovingGraphRelResolvedAngularTiltExposureHeliumFormula

/-! # The signed window in the backwards continuation -/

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

theorem split_at (t : ℝ) (y : Species.Momentum) :
    Real.exp (-freq 1950*t) * (pick square y * Real.exp (-dipole y * (-t))) =
      pick (signedPart t) y + pick (restPart t) y := by
  unfold pick
  split
  · unfold signedPart restPart
    have j : Real.exp (-freq 1950*t) * (square (kinetic y.2) * Real.exp (-dipole y * (-t))) =
        spectrum t (kinetic y.2) := by
      rw [mul_left_comm,← Real.exp_add,spectrum,dipole]
      congr 2
      ring
    rw [j]
    rcases lt_or_ge (kinetic y.2) 2000 with v|v
    · rw [indicator_of_mem (mem_Iio.mpr v),indicator_of_notMem (notMem_Ici.mpr v),add_zero]
    rw [indicator_of_notMem (notMem_Iio.mpr v),indicator_of_mem (mem_Ici.mpr v),zero_add]
  simp

theorem split_wave (q L : ℝ) (X : PhaseHilbert) (p : 0 ≤ t) :
    Real.exp (-freq 1950*t) • wave q L dipole (pick square) X (-t) =
      read q L (pick (signedPart t)) X + read q L (pick (restPart t)) X := by
  let T := NormedSpace.exp ((- -t) • dipole_mask.transform) X
  rw [wave_eq _ _ dipole_mask square_mask,
    ← (signed_mask p).read,← (rest_mask p).read,← map_add,← map_smul]
  apply congrArg (current q L)
  apply Lp.ext
  filter_upwards [Lp.coeFn_smul (Real.exp (-freq 1950*t)) (square_mask.transform T),
    Lp.coeFn_add ((signed_mask p).transform X) ((rest_mask p).transform X),
    square_mask.ae T,exponential_ae dipole_mask X (-t),
    (signed_mask p).ae X,(rest_mask p).ae X] with z a b c e f g
  change (Real.exp (-freq 1950*t) • square_mask.transform T : PhaseHilbert) z = _
  change T z = _ at e
  rw [a,b,Pi.smul_apply,Pi.add_apply,smul_eq_mul,c,e,f,g,← mul_assoc,← mul_assoc,
    mul_assoc (Real.exp _) (pick square z.2) _,split_at,add_mul]

end Helium

end Exposure

end Onset
end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
