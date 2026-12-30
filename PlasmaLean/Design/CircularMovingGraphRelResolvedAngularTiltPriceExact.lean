/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedAngularTiltPriceSpan

/-! # Exact identification of the exceptional axis on every subunit band -/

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
variable {e : Space} {r : ℝ}

theorem zero_reference (u : Traces v) (h : 0 < r)
    (sub : thickening (2*r) (closure (Mollifier.inside v)) ⊆ outsideRegion v)
    (n : ∀ q, ⟪e,sheet v q⟫ = 0) {p : Space}
    (a : fraction r (outsideRegion v) p < 1) :
    ⟪e,sheetCurrent r (sheets v) u.weight p⟫ = 0 := by
  let G (y : Space) := Mollifier.density r (p-y) • u.weight y
  have i : Integrable G (sheets v) := by
    obtain ⟨M,c⟩ := (Mollifier.smooth r).continuous.bounded_above_of_compact_support
      (Mollifier.compact h)
    exact u.integrable.bdd_smul M
      ((Mollifier.smooth r).continuous.comp
        (continuous_const.sub continuous_id)).aestronglyMeasurable
      (Eventually.of_forall fun _ => c _)
  rw [sheetCurrent,← integral_inner i]
  apply integral_eq_zero_of_ae
  filter_upwards [u.support] with y f
  unfold G
  rw [real_inner_smul_right]
  rcases f with x | x
  · have k : r ≤ ‖p-y‖ := by
      rw [← dist_eq_norm]
      by_contra! l
      apply a.ne
      apply fraction_inside h
      intro z g
      apply sub
      exact mem_thickening_iff.mpr ⟨y,frontier_subset_closure x,
        by linarith [dist_triangle z p y,mem_ball.mp g]⟩
    rw [Mollifier.zero h k,zero_mul]
    rfl
  rw [u.last.front] at x
  obtain ⟨q,rfl⟩ := x
  rw [sheet_value u,n,mul_zero]
  rfl

theorem zero_band (d : BalancedPulse b W S w Λ L F hi rate)
    (sub : thickening (2*(w/Λ)) (closure (Mollifier.inside v)) ⊆ outsideRegion v)
    (n : ∀ q, ⟪e,sheet v q⟫ = 0) (a : δ < 1) :
    Perpendicular d (rim v w Λ δ) e := by
  filter_upwards [ae_restrict_mem (measurable_rim (d:=d) δ)] with p i
  have t := fraction_expand d.length (w/Λ) v.v.dom.oo.measurableSet p
  have j := current_expand d.length (w/Λ) (sheets v) u.measurable p
  rw [mul_div_cancel₀ _ d.length.ne'] at t j
  have q : fraction (w/Λ) (outsideRegion v) (Λ⁻¹ • p) < 1 := t.symm.trans_lt (i.2.trans_lt a)
  change ⟪e,sheetCurrent w (Mollifier.surface Λ (sheets v))
    (fun y => u.weight (Λ⁻¹ • y)) p⟫ = 0
  rw [j,real_inner_smul_right,zero_reference u (div_pos d.width d.length) sub n q,mul_zero]

/-- The same axis criterion applies before choosing the width, length,
launch, response rates or positive subunit detection threshold. -/
theorem trace_iff (v : Device τ β) :
    ∃ r > (0:ℝ), ∀ {w Λ : ℝ}, w/Λ < r →
      ∀ {u : Traces v} {J : Gaps u} {S : ℝ → Ray.MatrixField}
        {c ε M L F : ℝ} {x : Zone v.a c 1} {W : Set Space} {hi : Rel.Collision.A+7000 ≤ F}
        {rate : Fin 6 → ℝ → ℝ} {b : Family J x (chargeUnit ε) M 10}
        (d : BalancedPulse b W S w Λ L F hi rate),
      ∀ δ ∈ Ioo (0:ℝ) 1, ∀ e : Space,
        Perpendicular d (rim v w Λ δ) e ↔ ∀ q, ⟪e,sheet v q⟫ = 0 := by
  obtain ⟨R,h⟩ := outer_rolling v
  obtain ⟨η,k,j⟩ := v.v.dom.ci.exists_cthickening_subset_open v.v.dom.oo v.v.nested
  refine ⟨min R (η/2),lt_min h.positive (half_pos k),?_⟩
  intro w Λ hr u J S c ε M L F x W hi rate b d δ m e
  obtain ⟨r,l⟩ := lt_min_iff.mp hr
  have q : thickening (2*(w/Λ)) (closure (Mollifier.inside v)) ⊆ outsideRegion v :=
    (thickening_subset_cthickening _ _).trans
      ((cthickening_mono (by linarith only [l] : 2*(w/Λ) ≤ η) _).trans j)
  constructor
  · intro i z
    rw [← sheet_value u]
    exact sharp_projection h r m.1 i (outer_point u z)
  exact fun n => zero_band d q n m.2

end Sensor
end Onset

end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
