/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedAngularTiltPriceSpan
public import PlasmaLean.Design.CircularMovingGraphRelResolvedAngularTiltTritiumEdgeLocal

/-! # An angular margin uniform over all orientations of a detector -/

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

open Rel.Transfer Rel.Kernel.Local.Reaction

open Velocity LaunchStress

/-- The signed projection stays strictly inside a cone throughout a
fixed-size ball around a point of the outer interface. -/
def Cap (u : Traces v) (κ : ℝ) (E : Space) : Prop :=
  ∃ p ∈ frontier (outsideRegion v), ∃ σ : ℝ, |σ| = 1 ∧
    ∀ y ∈ ball p κ, κ*‖u.weight y‖ < ⟪σ • E,u.weight y⟫

theorem near_cap {V : Space → Space} {E p : Space} {σ : ℝ}
    (i : ContinuousAt V p) (k : 0 < ⟪σ • E,V p⟫) :
    ∀ᶠ z : ℝ × Space in 𝓝 ((0:ℝ),E),
      ∀ y ∈ ball p z.1, z.1 * ‖V y‖ < ⟪σ • z.2,V y⟫ := by
  let f := fun z : (ℝ × Space) × Space =>
    ⟪σ • z.1.2,V z.2⟫ - z.1.1*‖V z.2‖
  have c : ContinuousAt f (((0:ℝ),E),p) := by
    have w' : ContinuousAt (fun z : (ℝ × Space) × Space => V z.2) ((0,E),p) :=
      ContinuousAt.comp (x := (((0:ℝ),E),p)) (f := Prod.snd) i continuousAt_snd
    exact ((continuousAt_const (y:=σ)).smul continuousAt_fst.snd).inner w' |>.sub
      (continuousAt_fst.fst.mul w'.norm)
  have a : 0 < f ((0,E),p) := by simpa [f] using k
  obtain ⟨r,o,g⟩ := Metric.mem_nhds_iff.mp (c.preimage_mem_nhds (lt_mem_nhds a))
  filter_upwards [ball_mem_nhds ((0:ℝ),E) o] with z e
  intro y hy
  have l : z.1 < r :=
    (le_abs_self z.1).trans_lt (by
      have d := (max_lt_iff.mp (show max (dist z.1 0) (dist z.2 E) < r from e)).1
      simpa [Real.dist_eq] using d)
  exact sub_pos.mp (show 0 < f (z,y) from g (mem_ball.mpr
    (show max (dist z (0,E)) (dist y p) < r from max_lt e ((mem_ball.mp hy).trans l))))

theorem caps (u : Traces v) (s : Sensor.SharpSpan v) :
    ∃ κ ∈ Ioc (0:ℝ) 1, ∀ E : Space, ‖E‖ = 1 → Cap u κ E := by
  have t : ∀ᶠ κ in 𝓝 (0:ℝ), ∀ E ∈ sphere (0:Space) 1, Cap u κ E := by
    apply (isCompact_sphere (0:Space) 1).eventually_forall_of_forall_eventually
    intro E h
    obtain ⟨q,m⟩ := s E (mem_sphere_zero_iff_norm.mp h)
    let p := (outerFace v).F q
    have j := Sensor.outer_point u q
    rw [← Sensor.sheet_value u] at m
    obtain ⟨σ,b,k⟩ : ∃ σ : ℝ, |σ| = 1 ∧ 0 < ⟪σ • E,u.weight p⟫ := by
      rcases lt_or_gt_of_ne m with l|l
      · exact ⟨-1,by simp,by rw [real_inner_smul_left,neg_one_mul]; exact neg_pos.mpr l⟩
      exact ⟨1,abs_one,by rw [one_smul]; exact l⟩
    filter_upwards [near_cap (Sensor.weight_continuous u j) k] with z e
    exact ⟨p,j,σ,b,e⟩
  have u₁ : ∀ᶠ κ in 𝓝[>] (0:ℝ), κ ∈ Ioc (0:ℝ) 1 := Ioc_mem_nhdsGT zero_lt_one
  obtain ⟨κ,h,k⟩ := (u₁.and (t.filter_mono nhdsWithin_le_nhds)).exists
  exact ⟨κ,h,fun E i => k E (mem_sphere_zero_iff_norm.mpr i)⟩

end Helium

end Exposure

end Onset
end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
