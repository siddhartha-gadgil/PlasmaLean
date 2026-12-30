/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedAngularTiltTritiumRow

/-! # The tritium contribution is a divergence on each cold band -/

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


namespace Tritium
open Velocity LaunchStress

variable {a : Preparation} {Z : Zone a c 1} {q R G : ℝ} {Ω : Set Space} {Y : Data}
  (l : SpatialLaunch Z q R G K Ω Y)

theorem even_T (Z : Zone a c 1) (q : ℝ) (Y : Data) (z p : Space) :
    launch Z q Y (z,1,-p) = launch Z q Y (z,1,p) := by
  have k := dipole_rest Z q Y z p (show (1:Fin 6) ≠ 0 by decide)
    (show (1:Fin 6) ≠ 2 by decide)
  simp only [piece,Angular.part,Angular.odd] at k
  linarith

theorem no_rotation (l : SpatialLaunch Z q R G K Ω Y) (z B E : Space) :
    (∫ p, turned (launch Z q Y) q z B E (1,p)) = 0 := by
  rw [turned_slice (launch_test l),neg_eq_zero]
  let f := fun p : Space => launch Z q Y (z,1,p)*fieldTest q (Fields.cross B E) 1 p
  have m : (fun p => f (-p)) = fun p => -f p := by
    funext p
    simp [f,even_T,fieldTest,Average.V,Collision.H,neg_div]
  have k := congrArg (fun g : Space → ℝ => ∫ p, g p) m
  change (∫ p, f (-p)) = ∫ p, -f p at k
  rw [integral_neg_eq_self,integral_neg] at k
  change (∫ p, f p) = 0
  linarith

theorem streaming (l : SpatialLaunch Z q R G K Ω Y) (z E : Space) (B : Space → Space) :
    (∫ p, advect q 0 B (launch Z q Y) (z,1,p)*mobility q E (1,p)) =
      fieldDiv (fluxRow q (launch Z q Y) E) z := by
  have a := launch_test l
  have c : Continuous (fun p => (streamRow q E p,(0:Space))) :=
    (streamRow_cont _ _).prodMk continuous_const
  have u := Measure.ae_count_iff.mp (partial_integrable a z c).prod_right_ae 1
  have y := Measure.ae_count_iff.mp (turned_int a q z (B z) E).prod_right_ae 1
  simp_rw [advection q z E B]
  rw [integral_add u y,no_rotation l,add_zero,row_div a]

def tensorRow (_d : BalancedPulse b W S w Λ L F hi rate) (E : Space) :=
  fluxRow (chargeUnit ε) (launch x (chargeUnit ε) (J.state w Λ (S (w/Λ)))) E

theorem divergence (d : BalancedPulse b W S w Λ L F hi rate) (E z : Space)
    (h : ∀ᵐ u ∂Species.μ, reaction₀ d (z,u) = 0) :
    component d E z = -fieldDiv (tensorRow d E) z := by
  rw [component,tensorRow,← streaming d.profile.data z E (LaunchStress.magnetic v w Λ),
    ← integral_const_mul,← integral_neg]
  apply integral_congr_ae
  filter_upwards [Measure.ae_count_iff.mp (Measure.ae_ae_of_ae_prod h) 1] with p j
  rw [regularSlope,Pi.sub_apply,j,zero_sub,mobility,real_inner_comm _ E]
  ring

end Tritium

end Onset
end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
