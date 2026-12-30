/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedAngularTiltExposureHeliumSignal
public import PlasmaLean.Design.CircularMovingGraphRelMatchedRatios

/-! # A dimensionless stress tolerance for tritium anisotropy -/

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
open LaunchStress
open Bath (Direction)
open Rel.Transfer Rel.Kernel.Local Rel.Kernel.Local.Reaction
open Rel.Collision (Incident)
variable {i : Incident} {p q j : Space} {o : Direction} {a : ℝ}
variable {f : ℝ → ℝ}

theorem anisotropy_bound (g : Moments) {l P R δ κ : ℝ} {σ : Space →ₗ[ℝ] Space}
    (a : 0 < l) (b : 0 ≤ P) (k : κ ∈ Ioc (0:ℝ) 1)
    (m : δ ≤ 1/2) (small : 16*g.total*R^2*δ ≤ κ/24*g.Q)
    (stress : ∀ X : Space, |⟪σ X,X⟫| ≤ δ * P * ‖X‖^2)
    (u : Space) (s : ‖u‖ ≤ R) :
    |tensor (g.adjust weights l) (axes σ) u| ≤ κ/96 * g.count l (P+thirdTrace σ) := by
  have z := g.total_pos
  have t := g.quad
  have i := trace_bound stress
  have v := (abs_nonneg _).trans i
  have x : |tensor weights (axes σ) u| ≤ 2*(δ*P)*R^2 := by
    rw [deviator]
    refine (abs_sub _ _).trans ?_
    rw [abs_mul,abs_of_nonneg (sq_nonneg ‖u‖)]
    have e := pow_le_pow_left₀ (norm_nonneg u) s 2
    linarith only [stress u,mul_le_mul_of_nonneg_left e v,
      mul_le_mul_of_nonneg_right i (sq_nonneg ‖u‖)]
  rw [g.adjusted,abs_div,abs_of_pos (by positivity : 0 < l^2*g.Q),Moments.count]
  field_simp
  linarith only [mul_le_mul_of_nonneg_left x z.le,mul_le_mul_of_nonneg_right small b,
    mul_le_mul_of_nonneg_right (Moments.positive_pressure b m stress) (mul_pos k.1 t).le]

theorem perturbation_pair {κ N x y : ℝ} (k : κ ∈ Ioc (0:ℝ) 1)
    (a : |x| ≤ κ/96 * N) (b : |y| ≤ κ/96 * N) :
    |(N+x)-(N+y)| ≤ κ/24 * (N+y) := by
  have p : 0 ≤ N := nonneg_of_mul_nonneg_right ((abs_nonneg _).trans a)
    (div_pos k.1 (by norm_num))
  have q : N/2 ≤ N+y := by
    linarith only [(abs_le.mp b).1,mul_le_mul_of_nonneg_right k.2 p,p]
  rw [add_sub_add_left_eq_sub]
  exact (abs_sub _ _).trans (by linarith only [a,b,mul_le_mul_of_nonneg_left q k.1.le])

end Helium
end Exposure
end Onset

end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
