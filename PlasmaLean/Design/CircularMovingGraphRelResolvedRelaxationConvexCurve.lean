/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedRelaxationConvexSecant

/-! # Strict convexity of the normalized limiting energy -/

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

namespace Relaxation

variable (d : BalancedPulse b W S w Λ L F hi rate)
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  {P : MaxwellGroup.State →L[ℝ] H}
variable {x₁ x₂ : ℝ}
variable {η z : ℝ}
variable {u₁ u₂ : ℝ}

theorem secant_norm_convex (h : Visible (current₀ d) P)
    (a : 0 ≤ x₁) (b : 0 ≤ x₂) (k : 0 < x₁+x₂) :
    StrictConvexOn ℝ (Ioi 0) (fun t => ‖P (secant d.profile.data x₁ x₂ t)‖) := by
  refine ⟨convex_Ioi _,?_⟩
  intro s p t q e u v m n w
  have j := secant_convex d h a b k p q e m n w
  have r := h.norm_lt (secant_along d a b (add_pos (mul_pos m p) (mul_pos n q)).le) j
  rw [map_add,map_smul,map_smul] at r
  refine r.trans_le ((norm_add_le _ _).trans_eq ?_)
  rw [norm_smul,norm_smul,Real.norm_of_nonneg m.le,Real.norm_of_nonneg n.le]
  rfl

theorem curve_convex (h : Visible (current₀ d) P)
    (a : 0 ≤ x₁) (b : 0 ≤ x₂) (k : 0 < x₁+x₂) :
    StrictConvexOn ℝ (Ioi 0) (curve d.profile.data P x₁ x₂) := by
  refine ⟨convex_Ioi _,?_⟩
  intro s p t q e u v m n w
  have j := (secant_norm_convex d h a b k).2 p q e m n w
  have i := energyRate_strict (norm_nonneg _) j
  apply i.trans_le
  have f := (convexOn_pow (𝕜:=ℝ) 2).2
    (show ‖P (secant d.profile.data x₁ x₂ s)‖ ∈ Ici 0 from norm_nonneg _)
    (show ‖P (secant d.profile.data x₁ x₂ t)‖ ∈ Ici 0 from norm_nonneg _) m.le n.le w
  simp only [curve,energyRate,smul_eq_mul] at f ⊢
  linarith only [mul_le_mul_of_nonneg_left f unit_pos.le]

end Relaxation

end Onset
end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
