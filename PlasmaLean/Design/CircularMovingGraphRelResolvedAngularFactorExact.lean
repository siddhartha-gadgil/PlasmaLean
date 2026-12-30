/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedAngularFactorBound

/-! # Exact drag factors on the launched ion and electron velocity packets -/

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



def dragD (b : Mixture) (s : ℝ) :=
  (2*(b.moments s).AE / (s^5 * (b.moments s).determinant)) * radialMultiplier b.D (masses 0) s

def dragE (b : Mixture) (s : ℝ) :=
  (2*(b.moments s).AD / (s^5 * (b.moments s).determinant)) * radialMultiplier b.E (masses 2) s

theorem rate_exact (l : SpatialLaunch Z q R G K Ω Y)
    (i : Fin 6) (z : Space) (D : Matched.Seed) (a m : ℝ)
    (g : Invariant D.packet.f)
    (e : ∀ y, rateKernel Z q Y (unitRate i) z (i,y) =
      -electricMap (drag D a (Y.scale z) m (Y.current z) y)) :
    dipoleSlope Z q Y (unitRate i) z =
      -((a * radialMultiplier D m (Y.scale z)) • electricMap (Y.current z)) := by
  obtain ⟨v,k⟩ := rate_slice l i z
  have hf : Integrable (drag D a (Y.scale z) m (Y.current z)) := by
    refine (Species.readE.integrable_comp v.neg).congr ?_
    filter_upwards with y
    simp only [Pi.neg_apply,e,neg_neg,read_source]
  rw [k]
  simp only [e,integral_neg]
  rw [electricMap.integral_comp_comm hf,drag_exact g hf,map_smul]

theorem exact_coefficients (l : SpatialLaunch Z q R G K Ω Y)
    (p : q ≠ 0) (z : Space) :
    dipoleSlope Z q Y (unitRate 0) z =
      -(dragD (calibrated Z) (Y.scale z) • electricMap (Y.current z)) ∧
    dipoleSlope Z q Y (unitRate 2) z =
      -(dragE (calibrated Z) (Y.scale z) • electricMap (Y.current z)) :=
  ⟨rate_exact l _ z (calibrated Z).D _ _ (deuterium Z) (kernel_D p z),
    rate_exact l _ z (calibrated Z).E _ _ (electrons Z) (kernel_e p z)⟩

theorem dragD_cont (b : Mixture) :
    ContinuousOn (dragD b) (Ioc (0:ℝ) 1) :=
  ((continuousOn_const (c:=2*Layer.A b.E.law)).div ((continuousOn_id.pow _).mul b.smooth_det.continuous.continuousOn)
    (fun s (h : s ∈ Ioc (0:ℝ) 1) => mul_ne_zero (pow_ne_zero 5 h.1.ne') (b.moments s).invertible.ne')).mul
      (radial_multiplier_cont b.D (masses 0))

theorem dragE_cont (b : Mixture) :
    ContinuousOn (dragE b) (Ioc (0:ℝ) 1) :=
  ((continuousOn_const (c:=2*Layer.A b.D.law)).div ((continuousOn_id.pow _).mul b.smooth_det.continuous.continuousOn)
    (fun s (h : s ∈ Ioc (0:ℝ) 1) => mul_ne_zero (pow_ne_zero 5 h.1.ne') (b.moments s).invertible.ne')).mul
      (radial_multiplier_cont b.E (masses 2))

end Onset
end Resolved

end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
