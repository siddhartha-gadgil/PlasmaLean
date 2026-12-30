/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedAngularTiltTritiumNegative
public import PlasmaLean.Design.CircularMovingGraphRelResolvedAngularTiltPriceTorus
public import PlasmaLean.Design.CircularMovingGraphRelResolvedAngularTiltPriceDetect
public import PlasmaLean.Design.CircularMovingGraphRelResolvedAngularPlaneBound
public import PlasmaLean.Design.CircularMovingGraphRelResolvedOnsetPlaneSupport
public import PlasmaLean.Design.CircularMovingGraphRelResolvedAngularOpposed

/-! # A radial supporting plane with a unique point of contact -/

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

/-- At a maximal-radius point the height gap controls squared distance
to the point, even for a nonconvex vessel. -/
structure Radial (v : Device τ β) (p n : Space) : Prop where
  atEdge : p ∈ frontier (outsideRegion v)
  radius : 0 < ‖p‖
  unit : ‖n‖ = 1
  height : ⟪p,n⟫ = ‖p‖
  bounds : ∀ z ∈ closure (outsideRegion v), ⟪z,n⟫ ≤ ‖p‖
  gap : ∀ z ∈ closure (outsideRegion v), ‖z-p‖^2 ≤ 2*‖p‖*(‖p‖ - ⟪z,n⟫)

theorem radial_point (v : Device τ β) : ∃ p n, Radial v p n := by
  let O := outsideRegion v
  have o : IsOpen O := v.v.dom.oo
  have a : O.Nonempty :=
    ⟨_,v.v.dom.nested (v.pair.first (mem_range_self (0:Plane)))⟩
  have y : ∃ z ∈ O, z ≠ 0 := by
    obtain ⟨z,g⟩ := a
    by_cases k : z = 0
    · subst z
      have t : ∀ᶠ x in 𝓝[≠] (0 : Space), x ∈ O :=
        mem_nhdsWithin_of_mem_nhds (o.mem_nhds g)
      exact (t.and eventually_mem_nhdsWithin).exists
    exact ⟨z,g,k⟩
  obtain ⟨z,q,h⟩ := y
  obtain ⟨p,m,l⟩ := v.v.dom.co.exists_isMaxOn a.closure continuous_norm.continuousOn
  have b : 0 < ‖p‖ := (norm_pos_iff.mpr h).trans_le (l (subset_closure q))
  let n := ‖p‖⁻¹ • p
  have u : ‖n‖ = 1 := by
    unfold n
    rw [norm_smul,Real.norm_of_nonneg (inv_pos.mpr b).le,inv_mul_cancel₀ b.ne']
  have j : ‖p‖ • n = p := smul_inv_smul₀ b.ne' _
  have f : ⟪p,n⟫ = ‖p‖ := by
    conv_lhs => lhs; rw [← j]
    rw [real_inner_smul_left,real_inner_self_eq_norm_sq,u,one_pow,mul_one]
  have k (y) (e : y ∈ closure O) : ⟪y,n⟫ ≤ ‖p‖ :=
    (real_inner_le_norm _ _).trans (by rw [u,mul_one]; exact l e)
  refine ⟨p,n,⟨m,?_⟩,b,u,f,k,?_⟩
  · intro i
    have w : IsLocalMax (innerSL ℝ n) p := by
      filter_upwards [mem_interior_iff_mem_nhds.mp i] with x y
      change ⟪n,x⟫ ≤ ⟪n,p⟫
      rw [real_inner_comm x n,real_inner_comm p n,f]
      exact k _ (subset_closure y)
    have g := w.hasFDerivAt_eq_zero ((innerSL ℝ n).hasFDerivAt)
    have e : ⟪n,n⟫ = 0 := by rw [← innerSL_apply_apply,g]; rfl
    rw [real_inner_self_eq_norm_sq,u,one_pow] at e
    exact one_ne_zero e
  intro y e
  have h : ⟪y,p⟫ = ‖p‖ * ⟪y,n⟫ := by rw [← real_inner_smul_right,j]
  rw [norm_sub_sq_real,h]
  nlinarith only [sq_le_sq₀ (norm_nonneg y) b.le |>.mpr (l e)]

end Tritium

end Onset
end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
