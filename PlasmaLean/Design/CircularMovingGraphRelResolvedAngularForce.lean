/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedAngularTransport

/-! # The launch force identity on every inactive fiber -/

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


theorem read_source (y : Space) : readE (electricMap y) = y := by
  change readE (Species.electric y) = y
  ext i
  fin_cases i <;> simp [readE,Species.electric]

theorem initial_scale (d : BalancedPulse b W S w Λ L F hi rate) (y : Space) :
    (J.state w Λ (S (w/Λ))).scale y ∈ Ioc (0:ℝ) 1 :=
  cold_range (Mollifier.range d.width (expand Λ (outsideRegion v)) y)

theorem initial_symm (d : BalancedPulse b W S w Λ L F hi rate) (y e t : Space) :
    ⟪(J.state w Λ (S (w/Λ))).stress y e,t⟫ = ⟪e,(J.state w Λ (S (w/Λ))).stress y t⟫ :=
  d.stress.symmetric (Λ⁻¹ • y) e t

theorem launch_force (r : Measurement dc) (p : ∀ i, 0 ≤ α i) :
    let Y := J.state w Λ (S (w/Λ))
    let G := LaunchStress.magnetic v w Λ
    ∀ᵐ y, (∀ᵐ u ∂Species.μ, reaction₀ dc (y,u) = 0) →
      ∀ e : Space, ⟪e,readE (intercept dc y)⟫ =
        chargeUnit ε * Velocity.response (calibrated x) Y G y e := by
  intro Y G
  obtain ⟨j,m,h⟩ := matched_phase r p
  filter_upwards [intercept_ae dc r p,uncut_part (chargeUnit ε) j (inherited m h)] with y k i z e
  rw [k,i.2,← readE.integral_comp_comm i.1,← integral_inner (readE.integrable_comp i.1),
    ← Velocity.transport dc.profile.data (fun u => (initial_scale dc u).1)
      (initial_symm dc) G y e]
  apply integral_congr_ae
  filter_upwards [z] with t a

  change ⟪e,readE (regularSlope dc (y,t) • (charges (chargeUnit ε) t.1 •
      electricMap (Average.V (masses t.1) t.2)))⟫ = _
  rw [regularSlope,Pi.sub_apply,a,zero_sub,map_smul,map_smul,read_source,
    real_inner_smul_right,real_inner_smul_right,Velocity.mobility,neg_mul]

end Onset
end Resolved

end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
