/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedAngularPlaneBalance

/-! # Transferring the strict normal stress margin to the two weighted rows -/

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

open LaunchStress

variable (d : BalancedPulse b W S w Λ L F hi rate)


variable {η κ : ℝ} {h g : ℝ → ℝ}



theorem weighted_row {a C z t : ℝ} {P Q e : Space}
    (p : 0 ≤ z) (m : z ≤ η) (w : Weights h g η)
    (i : ‖P‖ ≤ C*z) (j : ‖Q‖ ≤ C*z)
    (u : a*z ≤ ⟪Q - t • P,e⟫)
    (k : 0 < z → g z = h z * t) :
    a*z*h z ≤ ⟪h z • Q - g z • P,e⟫ := by
  rcases eq_or_lt_of_le p with b | b
  · subst z
    rw [mul_zero] at i j
    simp [norm_le_zero_iff.mp i,norm_le_zero_iff.mp j]
  rw [k b,← smul_smul,← smul_sub,real_inner_smul_left,mul_comm]
  exact mul_le_mul_of_nonneg_left u (w.hpos z ⟨b,m⟩).le

theorem plane_region (v : Device τ β) (l : 0 < Λ) :
    IsOpen (expand Λ (outsideRegion v)) ∧ (expand Λ (outsideRegion v)).Nonempty ∧
      Bornology.IsBounded (expand Λ (outsideRegion v)) := by
  let z := Forms.torusMap v.pair.R v.pair.z 0
  have a : z ∈ outsideRegion v := v.v.dom.nested (v.pair.first ⟨0,rfl⟩)
  exact ⟨region_open v Λ,⟨Λ • z,(expand_mem l).mpr a⟩,
    expand_bounded l (v.v.dom.co.isBounded.subset subset_closure)⟩

theorem plane_gate (b : Family J x (chargeUnit ε) M 10)
    (d : BalancedPulse b W S w Λ L F hi rate) (a : 0 < δ) :
    ∃ η ∈ Ioc (0:ℝ) 1, η ≤ δ ∧
    ∀ᵐ z, fraction w (expand Λ (outsideRegion v)) z ∈ Ioc (0:ℝ) η →
      ∀ᵐ u ∂Species.μ, reaction₀ d (z,u) = 0 := by
  obtain ⟨q,i,u⟩ := low_reaction b
  refine ⟨min 1 (min δ q),⟨lt_min one_pos (lt_min a i), min_le_left _ _⟩,
    (min_le_right _ _).trans (min_le_left _ _),?_⟩
  filter_upwards [u d] with z h p
  exact h (p.2.trans ((min_le_right _ _).trans (min_le_right _ _)))

end Onset
end Resolved

end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
