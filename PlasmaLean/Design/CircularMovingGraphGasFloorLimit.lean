/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphGasFloorBound

/-! # The angular temperature floor from local weighted velocity convergence -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Bath
open Fields MeasureTheory Set
open scoped ENNReal RealInnerProductSpace

open Metric Filter Topology
variable {F c R b β T m ε : ℝ} {f M : Space → ℝ}

/-- Weighted local velocity discrepancy in (P11). -/
def velocityError (R : ℝ) (f M : Space → ℝ) :=
  ∫ v in closedBall (0 : Space) R, (1+‖v‖^2)*|f v-M v|

theorem AngularSlice.split_loss (a : AngularSlice F f)
    (i : Integrable (fun v => (1+‖v‖^2)*M v)) (pos : ∀ v, 0 ≤ M v) (R : ℝ) :
    (∫ v, floorLoss R f M v) = velocityError R f M +
      ∫ v in (closedBall (0 : Space) R)ᶜ, (1+‖v‖^2)*M v := by
  rw [← integral_add_compl measurableSet_closedBall (a.loss i R)]
  congr 1
  · apply setIntegral_congr_fun measurableSet_closedBall
    intro v hv
    rw [floorLoss,indicator_of_mem hv]
  · apply setIntegral_congr_fun measurableSet_closedBall.compl
    intro v hv
    rw [floorLoss,indicator_of_notMem hv,zero_sub,abs_neg,abs_of_nonneg (pos v)]

private theorem weighted_tail (i : Integrable (fun v => (1+‖v‖^2)*M v)) :
    Tendsto (fun R => ∫ v in (closedBall (0 : Space) R)ᶜ, (1+‖v‖^2)*M v)
      atTop (𝓝 0) := by
  have e : (⋂ R : ℝ, (closedBall (0 : Space) R)ᶜ) = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro v hv
    exact mem_iInter.mp hv ‖v‖ (by simp)
  have h := tendsto_setIntegral_of_antitone
    (s:=fun R : ℝ => (closedBall (0 : Space) R)ᶜ)
    (fun _ => measurableSet_closedBall.compl)
    (fun _ _ h => compl_subset_compl.mpr (closedBall_subset_closedBall h))
    ⟨0,i.integrableOn⟩
  simpa only [e,setIntegral_empty] using h

/-- One finite speed cutoff and one tolerance give both floors, for any
admissible density and without any uniform control of its high-speed moments. -/
theorem angular_ball_floor (F : ℝ) (pt : 0 < T) (pm : 0 < m)
    (pb : 0 < b) (pe : 0 < ε) (et : ε < T) :
    ∃ R η : ℝ, 0 < R ∧ 0 < η ∧ ∀ f : Space → ℝ, AngularSlice F f →
      velocityError R f (fun v => b*gasMax (m/(2*T)) v) ≤ η →
      b-ε ≤ (∫ v, f v) ∧ 0 < (∫ v, f v) ∧
      (∀ u, 0 ≤ ∫ v, centerDefect (3*(T-ε)/m) u f v) ∧
      T-ε ≤ sliceTemperature m f := by
  obtain ⟨r,d,pr,pd,h⟩ := angular_floor_threshold F pt pm pb pe et
  have p : 0 < m/(2*T) := by positivity
  have i := (maxwell_slice p pb).weight
  obtain ⟨R,hr,ht⟩ := ((eventually_ge_atTop r).and
    ((weighted_tail i).eventually (gt_mem_nhds (half_pos pd)))).exists
  refine ⟨R,d/2,pr.trans_le hr,half_pos pd,?_⟩
  intro f a err
  apply h R hr f a
  rw [a.split_loss i (fun v => mul_nonneg pb.le (gasMax_pos p v).le)]
  exact (add_le_add err ht.le).trans (by linarith)

/-- Uniform-in-time, almost-everywhere-in-space version of (P11) to (P2).
The time sets and spatial measures may vary with the scale. The single exceptional
set for each scale and time also works for every trial mean in (P12). -/
theorem angular_floor_limit {ι : Type*} {l : Filter ι}
    (times : ι → Set ℝ) (coreMeasure : ι → Measure Space)
    (g : ι → ℝ → Space → Space → ℝ) (pt : 0 < T) (pm : 0 < m) (pb : 0 < b)
    (finite : ∀ᶠ L in l, ∀ t ∈ times L, ∀ᵐ x ∂coreMeasure L, AngularSlice F (g L t x))
    (localError : ∀ R : ℝ, 0 < R → ∀ d : ℝ, 0 < d →
      ∀ᶠ L in l, ∀ t ∈ times L, ∀ᵐ x ∂coreMeasure L,
        velocityError R (g L t x) (fun v => b*gasMax (m/(2*T)) v) ≤ d)
    (pe : 0 < ε) :
    ∀ᶠ L in l, ∀ t ∈ times L, ∀ᵐ x ∂coreMeasure L,
      b-ε ≤ (∫ v, g L t x v) ∧ 0 < (∫ v, g L t x v) ∧
      (∀ u, 0 ≤ ∫ v, centerDefect (3*(T-ε)/m) u (g L t x) v) ∧
      T-ε ≤ sliceTemperature m (g L t x) := by
  let e := min ε (T/2)
  have he : 0 < e := lt_min pe (half_pos pt)
  have ee : e ≤ ε := min_le_left _ _
  obtain ⟨R,d,pr,pd,h⟩ := angular_ball_floor F pt pm pb he
    ((min_le_right _ _).trans_lt (half_lt_self pt))
  filter_upwards [finite,localError R pr d pd] with L hf hl
  intro t ht
  filter_upwards [hf t ht,hl t ht] with x a err
  obtain ⟨low,pos,cent,temp⟩ := h _ a err
  refine ⟨by linarith,pos,?_,by linarith⟩
  intro u
  let c := 3*(T-e)/m
  have pc : 0 ≤ c := by
    have te : e < T := (min_le_right _ _).trans_lt (half_lt_self pt)
    exact div_nonneg (mul_nonneg (by norm_num) (by linarith)) pm.le
  have diff : 0 ≤ c - 3*(T-ε)/m := sub_nonneg.mpr
    (div_le_div_of_nonneg_right (by linarith) pm.le)
  have eq : centerDefect (3*(T-ε)/m) u (g L t x) =
      fun v => centerDefect c u (g L t x) v + (c-3*(T-ε)/m)*g L t x v := by
    funext v
    unfold centerDefect
    ring
  rw [eq,integral_add (a.defect pc u) (a.mass.const_mul _),integral_const_mul]
  exact add_nonneg (cent u) (mul_nonneg diff pos.le)

end PlasmaLean.Circular.Construction.Flow.Persist.Bath
