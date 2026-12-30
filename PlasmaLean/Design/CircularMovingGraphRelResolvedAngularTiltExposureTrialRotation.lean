/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedAngularTiltExposureStrong
public import PlasmaLean.Design.CircularMovingGraphRelStationaryAngular

/-! # Angular Green identity along coordinate rotations -/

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
variable {f g : Space → ℝ}

def wronskian (f g : Space → ℝ) (i : Fin 3) (x : Space) :=
  f x * deriv (curve g i x) 0 - g x * deriv (curve f i x) 0

def variation (f g : Space → ℝ) (i : Fin 3) (x : Space) (s : ℝ) :=
  curve f i x s * deriv (deriv (curve g i x)) s -
  curve g i x s * deriv (deriv (curve f i x)) s

theorem wronskian_cont (a : ContDiff ℝ 2 f) (b : ContDiff ℝ 2 g) (i : Fin 3) :
    Continuous (wronskian f g i) := by
  have t {u : Space → ℝ} (d : ContDiff ℝ 2 u) :
      Continuous (fun x => deriv (curve u i x) 0) :=
    (joint_deriv (n:=1) (curve_smooth d i)).continuous.comp
      (continuous_id.prodMk continuous_const)
  exact (a.continuous.mul (t b)).sub (b.continuous.mul (t a))

theorem variation_cont (a : ContDiff ℝ 2 f) (b : ContDiff ℝ 2 g) (i : Fin 3) :
    Continuous (Function.uncurry (variation f g i)) :=
  ((curve_smooth a i).continuous.mul (joint_second b i)).sub
    ((curve_smooth b i).continuous.mul (joint_second a i))

theorem wronskian_deriv (a : ContDiff ℝ 2 f) (b : ContDiff ℝ 2 g)
    (i : Fin 3) (x : Space) (s : ℝ) :
    HasDerivAt (fun r => wronskian f g i (Bath.AngleTest.orbit i x r))
      (variation f g i x s) s := by
  simp_rw [wronskian,orbit_first a,orbit_first b]
  have A := Bath.AngleTest.smooth a i x
  have B := Bath.AngleTest.smooth b i x
  have U := ((A.differentiable (by norm_num) s).hasDerivAt.mul
    (((B.deriv' (n:=1)).differentiable (by simp) s).hasDerivAt)).sub
    ((B.differentiable (by norm_num) s).hasDerivAt.mul
      (((A.deriv' (n:=1)).differentiable (by simp) s).hasDerivAt))
  unfold variation
  convert U using 1
  · rfl
  ring

end Dipole

end Exposure
end Onset
end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
