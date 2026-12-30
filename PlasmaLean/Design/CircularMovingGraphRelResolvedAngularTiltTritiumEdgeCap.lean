/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedAngularTiltTritiumEdgeLocal

/-! # An exterior positive gas fraction detects the charged sheet -/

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

theorem touch {O : Set Space} (o : IsOpen O) (h : 0 < r)
    {x : Space} (a : 0 < fraction r O x) (m : x ∉ closure O) :
    ∃ z ∈ frontier O, z ∈ ball x r := by
  obtain ⟨y,s,j⟩ := mem_thickening_iff.mp ((open_fraction o h x).mpr a)
  rw [dist_comm] at j
  by_contra! k
  have g : ball x r ⊆ O ∪ (closure O)ᶜ := by
    intro z u
    by_cases w : z ∈ closure O
    · exact Or.inl (by_contra fun q => k z ⟨w,fun v => q (interior_subset v)⟩ u)
    exact Or.inr w
  obtain ⟨z,_,p,q⟩ := (convex_ball x r).isPreconnected _ _ o isClosed_closure.isOpen_compl
    g ⟨y,j,s⟩ ⟨x,mem_ball_self h,m⟩
  exact q (subset_closure p)

/-- All contributions to the mollified current on this cap have one
strict sign. The cap can depend on the smoothing width. -/
theorem Radial.cap (a : Radial v p n) (u : Traces v)
    (h : 0 < ⟪E,u.weight p⟫) (m : 0 < r) :
    ∃ D : ℝ, (∃ x, D < ⟪x,n⟫ ∧ 0 < fraction r (outsideRegion v) x) ∧
    ∀ x, D < ⟪x,n⟫ → 0 < fraction r (outsideRegion v) x →
      0 < ⟪E,sheetCurrent r (sheets v) u.weight x⟫ := by
  obtain ⟨η,f,q⟩ := a.nearby u h
  let b := min η r
  have k : 0 < b := lt_min f m
  have i : b ≤ r := min_le_right _ _
  have l : b ≤ η := min_le_left _ _
  have s : 0 < r-b/2 := by linarith
  refine ⟨‖p‖ + r - b,?_,?_⟩
  · refine ⟨p+(r-b/2) • n,?_,positive_near m v.v.dom.oo (frontier_subset_closure a.atEdge) ?_⟩
    · rw [inner_add_left,real_inner_smul_left,real_inner_self_eq_norm_sq,a.unit,a.height]
      linarith
    rw [add_sub_cancel_left,norm_smul,Real.norm_of_nonneg s.le,a.unit]
    linarith
  intro x e t
  have g : x ∉ closure (outsideRegion v) := fun y => by linarith only [i,e,a.bounds x y]
  obtain ⟨z,w,d⟩ := touch v.v.dom.oo m t g
  refine sheet_positive u m ?_ w d
  rintro y ⟨c,j⟩
  apply q _ j
  have y₁ : ⟪x-y,n⟫ < r := by
    have o := real_inner_le_norm (x-y) n
    rw [a.unit,mul_one,← dist_eq_norm,dist_comm] at o
    exact lt_of_le_of_lt o c
  rw [inner_sub_left] at y₁
  linarith only [e,l,y₁]

end Tritium

end Onset
end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
