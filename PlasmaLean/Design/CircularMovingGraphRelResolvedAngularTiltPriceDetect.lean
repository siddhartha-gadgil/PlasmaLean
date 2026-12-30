/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedAngularTiltPriceContact

/-! # A sharp current projection is detectable in every positive band -/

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


namespace Sensor
variable {e p : Space} {R r : ℝ}

theorem sheet_sign (u : Traces v) (h : 0 < r) {x : Space}
    (n : ∀ y ∈ ball x r ∩ closure (outsideRegion v), 0 < ⟪e,u.weight y⟫)
    (q : p ∈ frontier (outsideRegion v)) (b : p ∈ ball x r) :
    ⟪e,sheetCurrent r (sheets v) u.weight x⟫ ≠ 0 := by
  let G (y : Space) := Mollifier.density r (x-y) • u.weight y
  have i : Integrable G (sheets v) := by
    obtain ⟨M,a⟩ := (Mollifier.smooth r).continuous.bounded_above_of_compact_support
      (Mollifier.compact h)
    exact u.integrable.bdd_smul M
      ((Mollifier.smooth r).continuous.comp
        (continuous_const.sub continuous_id)).aestronglyMeasurable
      (Eventually.of_forall fun _ => a _)
  have l (y : Space) (j : y ∈ ball x r) (m : y ∈ closure (outsideRegion v)) :
      0 < ⟪e,G y⟫ := by
    unfold G
    rw [real_inner_smul_right]
    exact mul_pos (Mollifier.positive h (by rw [← dist_eq_norm,dist_comm]; exact j))
      (n y ⟨j,m⟩)
  have pos : 0 ≤ᵐ[sheets v] (fun y => ⟪e,G y⟫) := by
    filter_upwards [u.contained] with y m
    by_cases j : y ∈ ball x r
    · exact (l _ j m).le
    simp only [Pi.zero_apply,G,Mollifier.zero h
      (show r ≤ ‖x-y‖ by rw [← dist_eq_norm,dist_comm]; exact le_of_not_gt j),
      zero_smul,inner_zero_right,le_refl]
  intro z
  rw [sheetCurrent,← integral_inner i] at z
  have eq := (integral_eq_zero_iff_of_nonneg_ae pos (i.const_inner e)).mp z
  have j : areaMeasure (outerFace v) ≤ sheets v := Measure.le_add_left le_rfl
  obtain ⟨y,ℓ,m,q⟩ := ((area_patch u.last q (isOpen_ball.mem_nhds b)).and_eventually
    ((u.contained.and eq).filter_mono (ae_mono j))).exists
  exact (l _ ℓ m).ne' q

theorem weight_continuous (u : Traces v) (q : p ∈ frontier (outsideRegion v)) :
    ContinuousAt u.weight p := by
  have i : p ∉ frontier (inside v) :=
    fun b => (show p ∉ outsideRegion v by rw [v.v.dom.oo.frontier_eq] at q; exact q.2)
      (v.v.nested (frontier_subset_closure b))
  refine (jump_continuous u.last u.extension.b.continuous
    v.v.correction.cy.continuous).continuousAt.congr ?_
  filter_upwards [isClosed_frontier.isOpen_compl.mem_nhds i] with z j
  exact (piecewise_eq_of_notMem (frontier (inside v)) _ _ j).symm

theorem sharp_sign (u : Traces v) (q : p ∈ frontier (outsideRegion v))
    (o : Rolling (outsideRegion v) R) (h : 0 < r) (m : r < R)
    (b : 0 < δ) (a : 0 < ⟪e,u.weight p⟫) :
    ∃ z, fraction r (outsideRegion v) z ∈ Ioo 0 δ ∧
      ⟪e,sheetCurrent r (sheets v) u.weight z⟫ ≠ 0 := by
  have c : ContinuousAt (fun y => ⟪e,u.weight y⟫) p :=
    continuousAt_const.inner (weight_continuous u q)
  obtain ⟨x,i,j,l⟩ := last_contact o h m q b (V:={y | 0 < ⟪e,u.weight y⟫})
    (c.preimage_mem_nhds (lt_mem_nhds a))
  exact ⟨x,i,sheet_sign u h (fun _ y => l y) q j⟩

end Sensor
end Onset

end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
