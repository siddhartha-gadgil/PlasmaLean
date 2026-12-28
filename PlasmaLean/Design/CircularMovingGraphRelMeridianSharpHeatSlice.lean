/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelMeridianSharpHeatMeasured
public import PlasmaLean.Design.CircularMovingGraphRelMeridianSharpHeatBudget

/-! # Projection of a spatial patch and the integrated kernel bound -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
open Bath.Burn Bath.Burn.Rel Rel.Mild CoilControl
open Rel.Kernel.Local.Reaction (Parameters)
open Rel.Transfer (Sensors)
open Fields MeasureTheory Set Filter Topology Metric Flight Flight.Species
open Pulse Cuts Real
open scoped RealInnerProductSpace Interval ContDiff NNReal
namespace Conduction.Transit.Heat

open Pulse Rel.Average Rel.Kernel Column.Change

variable {t u s h b R r z x y L a A K : ℝ}


open Bath Rel.Transfer Rel.Kernel.Local.Reaction Sample Transport MaxwellGroup PhaseMoment
variable {M N D J T ε : ℝ} {d : Calibrated} {par : Parameters}
    {f : ℝ → Space → Cell} {α : Fin 6 → ℝ} {i : Fin 6} {p X g : Space}
    {φ : Weight}

theorem slice_le (q : Cone.Tangent) (s : ℝ) : ‖q‖ ≤ ‖slice (q,s)‖ := by
  apply le_of_sq_le_sq _ (norm_nonneg _)
  simp only [EuclideanSpace.norm_sq_eq,Fin.sum_univ_two,Fin.sum_univ_three,slice_one,slice_zero,
    slice_two,Real.norm_eq_abs,sq_abs]
  linarith [sq_nonneg s]

theorem sheet_bound {G : ℝ → ℝ} (c : Continuous G) (i : Integrable G)
    (h : ∀ x, 0 ≤ G x) (R : ℝ) :
    (∫ x in closedBall (0:Space) (R+1), G (x 1)) ≤ sheetArea R * ∫ r, G r := by
  let H : Space → ℝ := (closedBall (0:Space) (R+1)).indicator (fun x => G (x 1))
  let B := closedBall (0:Cone.Tangent) (R+1)
  have j : Integrable H := (integrable_indicator_iff measurableSet_closedBall).mpr
    ((c.comp (show Continuous (fun x : Space => x 1) by fun_prop)).continuousOn.integrableOn_compact
      (isCompact_closedBall _ _))
  have q : Integrable (fun u : Cone.Tangent => B.indicator (fun _ => (1:ℝ)) u) :=
    (integrable_indicator_iff measurableSet_closedBall).mpr
      (integrableOn_const (isCompact_closedBall _ _).measure_ne_top)
  have m := q.mul_prod i
  rw [←integral_indicator measurableSet_closedBall]
  change (∫ x, H x) ≤ _
  rw [←slice_preserving.integral_comp slice.measurableEmbedding H]
  refine (integral_mono (slice_int j) m ?_).trans_eq ?_
  · rintro ⟨u,s⟩
    dsimp only [Function.comp_apply]
    unfold H
    by_cases e : slice (u,s) ∈ closedBall (0:Space) (R+1)
    · have l : u ∈ B := mem_closedBall_zero_iff.mpr ((slice_le _ _).trans (mem_closedBall_zero_iff.mp e))
      rw [indicator_of_mem e,indicator_of_mem l,slice_one,one_mul]
    rw [indicator_of_notMem e]
    exact mul_nonneg (indicator_nonneg (fun _ _ => zero_le_one) _) (h _)
  rw [integral_prod_mul,integral_indicator measurableSet_closedBall,setIntegral_const,
    smul_eq_mul,mul_one]
  rfl

variable {m γ : ℝ}

private theorem envelope_comp {X : Type} [TopologicalSpace X] {f g : X → ℝ}
    (u : Continuous f) (v : Continuous g) (p : ∀ x, 0 < f x) :
    Continuous (fun x => envelope (f x) (g x)) := by
  have h : Continuous (fun x => bell (f x) (g x)) := by
    unfold bell
    fun_prop (disch:=intro x; have := p x; positivity)
  unfold envelope first second third fourth
  fun_prop (disch:=intro x; have := p x; positivity)

theorem envelope_cont (pa : 0 < a) (pm : 0 < m) (pg : 0 < γ)
    (pb : 0 < b) (s z : ℝ) :
    Continuous (Function.uncurry (envelopeAt pa m γ s b z)) := by
  have h : Continuous (fun p : Space × ℝ => variance (spread pa m γ) s b p.1) :=
    continuous_const.add (continuous_const.mul ((spread_smooth pa pm _).continuous.comp continuous_fst))
  have k (p : Space × ℝ) : 0 < variance (spread pa m γ) s b p.1 :=
    variance_pos (spread_pos pa pm pg) pb _ _
  have j : Continuous (fun p : Space × ℝ => shift (normal m) s (p.2-z) p.1) :=
    (continuous_snd.sub continuous_const).add
      (continuous_const.mul ((normal_smooth pm).continuous.comp continuous_fst))
  exact envelope_comp h j k

theorem envelope_integral (pa : 0 < a) (pm : 0 < m) (pg : 0 < γ)
    (pb : 0 < b) (R s z : ℝ) (p : Space) :
    (∫ x in closedBall (0:Space) (R+1), envelopeAt pa m γ s b z p (x 1)) ≤
      sheetArea R * cost := by
  let u := variance (spread pa m γ) s b p
  have l : 0 < u := variance_pos (spread_pos pa pm pg) pb _ _
  have e : envelopeAt pa m γ s b z p = fun y => envelope u (y + (s*normal m p - z)) := by
    ext y
    unfold envelopeAt shift u
    congr 1
    ring
  rw [e]
  have c : Continuous (fun y => envelope u (y + (s*normal m p - z))) :=
    envelope_comp continuous_const (continuous_id'.add continuous_const) (fun _ => l)
  exact (sheet_bound c ((envelope_int l).comp_add_right _)
    (fun _ => envelope_nonneg _ _) R).trans_eq (by
      rw [integral_add_right_eq_self,envelope_mass l])

end Conduction.Transit.Heat
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
