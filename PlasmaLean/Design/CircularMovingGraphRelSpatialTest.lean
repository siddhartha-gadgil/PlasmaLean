/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelRetardedWhole
public import PlasmaLean.Design.CircularMovingGraphRelColumnTensorLimit
public import PlasmaLean.Design.CircularMovingGraphCutSITest

/-! # Single-species tests on the four thermal slots -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Pulse.Spatial
open Fields MeasureTheory Set Filter Topology Metric Column Sample FieldData
open GraphMetric.Cuts GraphMetric.Cuts.PhaseMoment Rel.Transfer Rel.Kernel.Local.Reaction
open PlasmaLean.Circular.Construction.Flow.Persist.Burn
open MaxwellGroup Flight Flight.Species RelJump
open Average (Spacetime V)
open scoped ENNReal ContDiff RealInnerProductSpace
/-- Momentum cutoff for one thermal component. -/
def bump (R : ℝ) : ContDiffBump (0 : Space) := ⟨|R|+1,|R|+2,by positivity,by linarith⟩

def clock : ContDiffBump (0 : ℝ) := ⟨11,12,by norm_num,by norm_num⟩

def select (R : ℝ) (i : Fin 6) (a h : Space → ℝ) : Weight :=
  fun j z => if j = i then (clock z.1 * a z.2.1) * (bump R z.2.2 * h z.2.2) else 0

variable {R t : ℝ} {i : Fin 6} {a h : Space → ℝ}

theorem select_test (R : ℝ) (i : Fin 6) (ca : ContDiff ℝ ∞ a)
    (ka : HasCompactSupport a) (ch : ContDiff ℝ ∞ h) :
    Test (select R i a h) ∧ ∀ j, ContDiff ℝ 2 (select R i a h j) := by
  have c (j) : ContDiff ℝ 2 (select R i a h j) := by
    unfold select
    by_cases e : j = i
    · simp only [ite_eq_left e]
      exact ((clock.contDiff.comp contDiff_fst).mul ((ca.of_le (by simp)).comp
        contDiff_snd.fst)).mul (((bump R).contDiff.comp contDiff_snd.snd).mul
          ((ch.of_le (by simp)).comp contDiff_snd.snd))
    simp [e,contDiff_const]
  refine ⟨⟨fun j => (c j).continuous,fun j => ?_⟩,c⟩
  apply HasCompactSupport.intro (clock.hasCompactSupport.prod (ka.prod (bump R).hasCompactSupport))
  intro z hz
  by_contra k
  unfold select at k
  split at k
  · exact hz ⟨subset_tsupport _ (left_ne_zero_of_mul (left_ne_zero_of_mul k)),
      subset_tsupport _ (right_ne_zero_of_mul (left_ne_zero_of_mul k)),
      subset_tsupport _ (left_ne_zero_of_mul (right_ne_zero_of_mul k))⟩
  exact k rfl

theorem select_local (ht : t ∈ Icc (0:ℝ) 10) (x : Space) {p : Space} (hp : p ∈ ball 0 R) :
    select R i a h i =ᶠ[𝓝 (t,x,p)] fun z => a z.2.1 * h z.2.2 := by
  have l : dist t 0 < clock.rIn := by
    rw [dist_zero_right,Real.norm_of_nonneg ht.1]
    exact ht.2.trans_lt (by norm_num [clock])
  have k : dist p 0 < (bump R).rIn :=
    (mem_ball.mp hp).trans_le ((le_abs_self R).trans (lt_add_one _).le)
  filter_upwards [(continuousAt_fst (p := (t,x,p))).preimage_mem_nhds
    (closedBall_mem_nhds_of_mem l), (continuousAt_snd.snd (x := (t,x,p))).preimage_mem_nhds
    (closedBall_mem_nhds_of_mem k)] with z hz he
  simp [select,clock.one_of_mem_closedBall (x := z.1) hz,
    (bump R).one_of_mem_closedBall (x := z.2.2) he]

theorem select_stream {X : Transport.Values} {m q : Fin 6 → ℝ}
    (ca : ContDiff ℝ ∞ a) (ch : ContDiff ℝ ∞ h)
    (ht : t ∈ Icc (0:ℝ) 10) (x : Space) {p : Space} (hp : p ∈ ball 0 R) :
    Transport.streaming m q (select R i a h) t x X (i,p) =
      a x * fderiv ℝ h p (q i • (readE X.1 + cross (V (m i) p) (readB X.1 + X.2))) +
      h p * fderiv ℝ a x (V (m i) p) := by
  let xx := (ContinuousLinearMap.fst ℝ Space Space).comp (ContinuousLinearMap.snd ℝ ℝ Point)
  let pp := (ContinuousLinearMap.snd ℝ Space Space).comp (ContinuousLinearMap.snd ℝ ℝ Point)
  have dx := (ca.differentiable (by simp) x).hasFDerivAt.comp (t,x,p) xx.hasFDerivAt
  have dp := (ch.differentiable (by simp) p).hasFDerivAt.comp (t,x,p) pp.hasFDerivAt
  have e : fderiv ℝ (fun z : ℝ × Point => a z.2.1 * h z.2.2) (t,x,p) = _ := (dx.mul dp).fderiv
  rw [Transport.streaming,Transport.kick_eq,(select_local ht x hp).fderiv_eq,e]
  rfl

theorem select_lap (ht : t ∈ Icc (0:ℝ) 10) (x : Space) {p : Space} (hp : p ∈ ball 0 R) :
    AngleTest.lap (fun v => select R i a h i (t,x,v)) p = a x * AngleTest.lap h p := by
  rw [← lap_scale]
  unfold AngleTest.lap
  apply Finset.sum_congr rfl
  intro j _
  have eq : AngleTest.curve (fun v => select R i a h i (t,x,v)) j p =
      AngleTest.curve (fun v => a x * h v) j p := by
    funext s
    apply (select_local ht x _).eq_of_nhds
    rw [mem_ball_zero_iff]
    exact lt_of_le_of_lt (le_of_sq_le_sq (le_of_eq (turn_norm_sq s (j,true) p))
      (norm_nonneg _)) (mem_ball_zero_iff.mp hp)
  rw [eq]

end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Pulse.Spatial
