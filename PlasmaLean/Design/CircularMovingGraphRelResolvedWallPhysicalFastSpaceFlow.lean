/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedWallPhysicalFastSpaceSection

/-! # Lipschitz continuity in the initial momentum distribution -/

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

namespace Resolved
open Kernel Flight Flight.Species Rel.Mild MaxwellGroup
open Rel.Kernel.Local.Reaction (Parameters Activation)
open Rel.Transfer (Sensors)
open Rel.Transfer.Sensors (shift)
open scoped Interval
open Pulse SheetRun Column
open Pulse.Discrepancy Pulse.Discrepancy.Exterior Pulse.Discrepancy.Comparison
open Pulse.Exterior Mollifier
open Forms Contract
open Mild.Pulse.Spatial Cuts Bath.Burn.Retain
open Burn.Operating hiding I Layer SpatialLedger SpatialErrors
open Rel.Kernel.Local.Reaction Rel.Transfer RelJump
open MeteredRun Conduction Planar.Kinetic

namespace WallPhysical
open Angular Pulse.Every
open Discrepancy.Rays
open Average (Spacetime)

variable {τ β c ε M w Λ L F : ℝ} {v : Device τ β}
    {x : Zone v.a c 1} {y : Zone v.a c 0.9} {rate : Fin 6 → ℝ → ℝ}
    {S : ℝ → Ray.MatrixField} {u : Traces v} {J : Gaps u}
    {W : Set Space} {hi : Rel.Collision.A + 7000 ≤ F}
    {b : Family J x (Spatial.chargeUnit ε) M 10}
variable {α : Fin 6 → ℝ}

variable {K : ℝ} {d : Loaded b W S w Λ}
    {η τ₀ : ℝ} {χ : Weight}

namespace Fast
variable {Y Z : Pulse.Exterior.Profile} {U V : ℝ → Cell}
    {f g : Species.Momentum → ℝ} {s t ρ : ℝ} {z z' : Space}
    {A : Set Space} {ψ : Weight}

theorem slope_agreement
    (r : ReferenceCell v.a (Sensors.radial _ b.box F hi) b.P 10 L Y U) (g : RadialTrial χ)
    (e : agreesWith χ A Y) (s : ℝ) (z : Space) (m : z ∈ A) (y : Species.Momentum) :
    eval (slopeWeight χ) s (z, y) = Pulse.Exterior.dt Y s y := by
  apply (g.slope s (z,y)).unique
  rw [show (fun t => eval χ t (z,y)) = fun t => Pulse.Exterior.value Y t y from
    funext fun t => e t z m y]
  exact slope_cell r.smooth s y

open Pulse.Exterior (value dt)

theorem flow_cost (e : CostAt b L hi K)
    (r : ReferenceCell v.a (Sensors.radial _ b.box F hi) b.P 10 L Y U)
    (r' : ReferenceCell v.a (Sensors.radial _ b.box F hi) b.P 10 L Z V)
    (p : t ∈ Icc 0 10) :
    eLpNorm (value Y t - value Z t) 2 Species.μ ≤
      eLpNorm (value Y 0 - value Z 0) 2 Species.μ * ENNReal.ofReal (Real.exp (K * t)) ∧
    (t ∈ Ioo 0 10 → eLpNorm (dt Y t - dt Z t) 2 Species.μ ≤
      eLpNorm (value Y t - value Z t) 2 Species.μ * ENNReal.ofReal K) := by
  let A := ball (0:Space) 1
  have m : MeasurableSet A := measurableSet_ball
  have u : A.Nonempty := ⟨0,mem_ball_self one_pos⟩
  have i : 0 < volume A := measure_ball_pos _ _ one_pos
  have j : volume A ≠ ⊤ := measure_ball_lt_top.ne
  obtain ⟨χ,g,l⟩ := local_trial r one_pos (show A ⊆ _ from ball_subset_closedBall)
  obtain ⟨ψ,g',l'⟩ := local_trial r' one_pos (show A ⊆ _ from ball_subset_closedBall)
  let B := regionalMask m
  obtain ⟨a⟩ := b.source F hi
  have s (u₀ : ℝ) := section_norm g.test g'.test m u (l u₀) (l' u₀)
  constructor
  · refine cancel_section i j (s t) (s 0) ?_
    exact path_cost (A:=B ∘ curve g.test) (B:=B ∘ curve g'.test)
      (U:=B ∘ curve g.slope_test) (V:=B ∘ curve g'.slope_test) (a:=a)
      (B.continuous.comp (curve_cont g.test)).continuousOn
      (B.continuous.comp (curve_cont g'.test)).continuousOn e
      (fun r₁ h => ⟨B.hasFDerivAt.comp_hasDerivAt r₁ (g.curve_deriv r₁),
        local_reference a r m g l h⟩)
      (fun r₁ h => ⟨B.hasFDerivAt.comp_hasDerivAt r₁ (g'.curve_deriv r₁),
        local_reference a r' m g' l' h⟩) t p
  intro q
  have k := section_norm g.slope_test g'.slope_test m u (slope_agreement r g l t)
    (slope_agreement r' g' l' t)
  exact cancel_section i j k (s t)
    ((LocalRHS.lipschitz e (local_reference a r m g l q)
      (local_reference a r' m g' l' q)).trans_eq (mul_comm ..))

end Fast

end WallPhysical
end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
