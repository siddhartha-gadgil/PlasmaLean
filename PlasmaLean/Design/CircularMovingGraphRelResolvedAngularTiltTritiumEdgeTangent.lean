/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedAngularTiltTritiumEdgeExposed

/-! # An oblique unit direction detecting the outer sheet -/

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
open Sensor
variable {n p E t₀ : Space} {r η D₀ : ℝ}

theorem Radial.tangent (a : Radial v p n) (u : Traces v) :
    ⟪n,u.weight p⟫ = 0 ∧ u.weight p ≠ 0 := by
  have f : p ∈ Set.range (outerFace v).F := u.last.front ▸ a.atEdge
  obtain ⟨q,m⟩ := f
  rw [← m,sheet_value u]
  refine ⟨?_,sheet_nonzero v q⟩
  rw [face_chart] at m
  have g : IsLocalMax ((innerSL ℝ n) ∘ Sensor.chart v) q := by
    refine Eventually.of_forall fun z => ?_
    change ⟪n,Sensor.chart v z⟫ ≤ ⟪n,Sensor.chart v q⟫
    rw [m,real_inner_comm p n,a.height,real_inner_comm]
    have w := outer_point u z
    rw [face_chart] at w
    exact a.bounds _ (frontier_subset_closure w)
  have x := g.hasFDerivAt_eq_zero (((innerSL ℝ n).hasFDerivAt).comp q
    (chart_diff v q).hasFDerivAt)
  obtain ⟨y,h⟩ := sheet_tangent v q
  rw [← h]
  exact congrArg (fun F : Plane →L[ℝ] ℝ => F y) x

/-- The same direction retains a longitudinal component and a positive
projection on the sheet current. -/
theorem Radial.oblique (a : Radial v p n) (u : Traces v) :
    ∃ t : Space, ‖t‖ = 1 ∧ ∃ r > (0:ℝ), ∃ E : Space, E = r • (n + (1/4:ℝ) • t) ∧
      ‖E‖ = 1 ∧ 0 < ⟪E,u.weight p⟫ := by
  obtain ⟨b,c⟩ := a.tangent u
  have l := norm_pos_iff.mpr c
  let t := ‖u.weight p‖⁻¹ • u.weight p
  have z : ‖t‖ = 1 := by
    unfold t
    rw [norm_smul,Real.norm_of_nonneg (inv_pos.mpr l).le,inv_mul_cancel₀ l.ne']
  let V := n + (1/4:ℝ) • t
  have q : 0 < ⟪V,u.weight p⟫ := by
    unfold V t
    rw [inner_add_left,real_inner_smul_left,b,zero_add,real_inner_smul_left,
      real_inner_self_eq_norm_sq]
    positivity
  have m : 0 < ‖V‖ := norm_pos_iff.mpr (by intro e; simp [e] at q)
  refine ⟨t,z,‖V‖⁻¹,inv_pos.mpr m,_,rfl,?_,?_⟩
  · change ‖‖V‖⁻¹ • V‖ = 1
    rw [norm_smul,Real.norm_of_nonneg (inv_pos.mpr m).le,inv_mul_cancel₀ m.ne']
  rw [real_inner_smul_left]
  exact mul_pos (inv_pos.mpr m) q

end Tritium

end Onset
end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
