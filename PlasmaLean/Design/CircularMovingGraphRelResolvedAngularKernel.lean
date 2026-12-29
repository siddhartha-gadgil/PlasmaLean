/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedAngularSlice

/-! # The deuteron and electron drag constants include the same determinant -/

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




theorem rateKernel_diag (i : Fin 6) (z p : Space) :
    rateKernel Z q Y (unitRate i) z (i,p) =
      (-(2/‖p‖^3) * piece Z q Y .dipole i z p * charges q i * (Collision.H (masses i) p)⁻¹)
        • electricMap p := by
  simp only [rateKernel,unitRate,ite_true,mul_one,Species.weight,Average.V]
  change _ • _ • electricMap (_ • p) = _
  rw [map_smul,smul_smul,smul_smul,mul_assoc]

theorem kernel_D (hq : q ≠ 0) (z p : Space) :
    let D := (calibrated Z).D
    let a := Y.scale z
    let k := (calibrated Z).moments a
    rateKernel Z q Y (unitRate 0) z (0,p) =
      -electricMap (drag D (2*k.AE/(a^5*k.determinant)) a (masses 0) (Y.current z) p) := by
  dsimp only
  rw [rateKernel_diag,dipole_D,drag,map_smul,← neg_smul]
  congr 1
  simp only [Moments.deuteron,real_inner_smul_left,real_inner_smul_right,
    show charges q 0 = q from rfl]
  field_simp

theorem kernel_e (hq : q ≠ 0) (z p : Space) :
    let D := (calibrated Z).E
    let a := Y.scale z
    let k := (calibrated Z).moments a
    rateKernel Z q Y (unitRate 2) z (2,p) =
      -electricMap (drag D (2*k.AD/(a^5*k.determinant)) a (masses 2) (Y.current z) p) := by
  dsimp only
  rw [rateKernel_diag,dipole_e,drag,map_smul,← neg_smul]
  congr 1
  simp only [Moments.electron,real_inner_smul_left,real_inner_smul_right,
    show charges q 2 = -q from rfl]
  field_simp

end Onset
end Resolved

end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
