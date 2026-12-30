/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedAngularTiltTritiumMixed

/-! # Oblique tritium stress is positive throughout the gas -/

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

variable (d : BalancedPulse b W S w Λ L F hi rate)
variable {n u₁ E : Space} {r : ℝ}

theorem row_positive (h : 0 < ε) (hn : ‖n‖ = 1) (hu : ‖u₁‖ = 1)
    (m : 0 < r) (j : E = r • (n + (1/4:ℝ) • u₁))
    {z : Space} (p : 0 < gasFraction v w Λ z) :
    0 < ⟪tensorRow d E z,n⟫ := by
  let g := d.profile.data.seed z
  have k := d.profile.data.prepared z
  obtain ⟨B,β,γ⟩ := directional k.physical (initial_scale d z).1
    (lt_of_lt_of_le (mul_pos (by norm_num) p) (launch_trace_lower d z))
  have y : (fun a => launch x (chargeUnit ε) (J.state w Λ (S (w/Λ))) (z,a)) = g.val :=
    k.profile.symm
  rw [tensorRow,mixed_row g z E n y]
  apply mixed_pos g E n u₁ (charge_pos h) m j β
  · unfold g
    rw [k.profile]
    exact (γ n hn).1
  unfold g
  rw [k.profile]
  exact (γ u₁ hu).2

theorem empty (E : Space) (z : Space) (p : ¬ 0 < gasFraction v w Λ z) :
    tensorRow d E z = 0 := by
  have h : z ∉ gas v w Λ := fun i => p ((open_fraction (region_open v Λ) d.width z).mp i)
  have g (p : Species.Momentum) :
      launch x (chargeUnit ε) (J.state w Λ (S (w/Λ))) (z,p) = 0 :=
    Classical.byContradiction fun g => h (d.initial.support _ g).1
  simp only [tensorRow,fluxRow,Velocity.moment,g,zero_smul,integral_zero]

theorem row_nonneg (h : 0 < ε) (hn : ‖n‖ = 1) (hu : ‖u₁‖ = 1)
    (m : 0 < r) (j : E = r • (n + (1/4:ℝ) • u₁)) (z : Space) :
    0 ≤ ⟪tensorRow d E z,n⟫ := by
  by_cases p : 0 < gasFraction v w Λ z
  · exact (row_positive d h hn hu m j p).le
  rw [empty d E z p,inner_zero_left]

theorem regular_tensor (E : Space) :
    ContDiff ℝ 1 (tensorRow d E) ∧ HasCompactSupport (tensorRow d E) :=
  row_regular (launch_test d.profile.data) _ _

end Tritium

end Onset
end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
