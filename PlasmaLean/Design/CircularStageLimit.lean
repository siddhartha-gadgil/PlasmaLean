/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularStage
public import PlasmaLean.Design.CircularUniformC2

/-! # Closing the circle equation from a repeatable stage estimate -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.CircleEquation
open Real Set Filter Schedule Topology

variable {τ s r δ : ℝ} {E : Plane → Plane} {k : ℕ}

private theorem Stage.lip {Y : ℝ → Plane} {c : ℝ} (h : Stage τ s r δ E k Y c)
    (hd : δ ≤ 1/2) (t u : ℝ) : |(Y t).1 - (Y u).1| ≤ |t-u|/2 := by
  have df : Differentiable ℝ Y := (h.smooth 1).differentiable (by norm_num)
  have bd (x : ℝ) : ‖deriv Y x‖ ≤ 1/2 := by
    have b := h.low 1 (by norm_num) x
    rw [iteratedDeriv_one] at b
    exact b.trans (le_trans (sub_le_self _ (by positivity)) hd)
  have a := (convex_univ : Convex ℝ (univ : Set ℝ)).norm_image_sub_le_of_norm_deriv_le
    (fun x _ => df x) (fun x _ => bd x) (mem_univ u) (mem_univ t)
  have b := (norm_fst_le _).trans a
  rw [Prod.fst_sub,Real.norm_eq_abs,Real.norm_eq_abs] at b
  linarith

/-- Successive stages give a genuine translated invariant circle. The
summable majorant follows from linear growth of the cut sizes, which is
already implied by their doubling. -/
theorem stage_limit_graph (hk : 2^64 ≤ k) (hd : δ ≤ 1/2) (hr : r ∈ Icc 2 4)
    (ce : ∀ x : Plane, x.2 ∈ Icc 1 5 → ContinuousAt E x)
    (start : Stage τ s r δ E k 0 0)
    (advance : ∀ l : ℕ, k ≤ l → ∀ Y c, Stage τ s r δ E l Y c →
      ∃ Z b, Stage τ s r δ E (Schedule.nextSize l) Z b ∧
        ∀ t, ‖Z t-Y t‖ ≤ 1/(l:ℝ)^2 ∧ |b-c| ≤ 1/(l:ℝ)^2) :
    CircleSolutionWith (fun H V => (ContDiff ℝ 17 H ∧ ContDiff ℝ 17 V) ∧
      (∀ x y, |(H x - x) - (H y - y)| ≤ |x-y|/2) ∧ (∀ x, |V x| ≤ 1/2)) τ s r E := by
  let State := {p : ℕ × (ℝ → Plane) × ℝ // k ≤ p.1 ∧ Stage τ s r δ E p.1 p.2.1 p.2.2}
  have step (p : State) : ∃ q : State, q.val.1 = nextSize p.val.1 ∧
      ∀ t, ‖q.val.2.1 t - p.val.2.1 t‖ ≤ 1/(p.val.1:ℝ)^2 ∧
        |q.val.2.2 - p.val.2.2| ≤ 1/(p.val.1:ℝ)^2 := by
    obtain ⟨Z,b,hz,bd⟩ := advance p.val.1 p.property.1 _ _ p.property.2
    have h : 2*p.val.1 ≤ nextSize p.val.1 := by
      exact_mod_cast (growth (hk.trans p.property.1)).double
    exact ⟨⟨(nextSize p.val.1,Z,b),p.property.1.trans (by omega),hz⟩,rfl,bd⟩
  choose nextState hn using step
  let seq : ℕ → State := Nat.rec ⟨(k,0,0),le_rfl,start⟩ (fun _ p => nextState p)
  let l := fun n => (seq n).val.1
  let Y := fun n => (seq n).val.2.1
  let c := fun n => (seq n).val.2.2
  let U := fun n t => (Y n t).1
  let V := fun n t => (Y n t).2
  have h (n : ℕ) : Stage τ s r δ E (l n) (Y n) (c n) := (seq n).property.2
  have size (n : ℕ) : (n:ℝ)+1 ≤ l n := by
    induction n with
    | zero =>
      have hk' : (1:ℝ) ≤ l 0 := by exact_mod_cast (show 1 ≤ l 0 from (by norm_num : 1 ≤ 2^64).trans
        (hk.trans (seq 0).property.1))
      simpa using hk'
    | succ n ih =>
      have he : l (n+1) = nextSize (l n) := (hn (seq n)).1
      rw [he,Nat.cast_succ]
      have g := growth (hk.trans (show k ≤ l n from (seq n).property.1))
      linarith [g.double,g.big]
  let a := fun n : ℕ => 1/((n:ℝ)+1)^2
  have sa : Summable a := by
    unfold a
    simpa using (summable_nat_add_iff 1).mpr
      (Real.summable_one_div_nat_pow.mpr (by norm_num : 1 < (2:ℕ)))
  have bound (n : ℕ) : 1/(l n:ℝ)^2 ≤ a n :=
    one_div_le_one_div_of_le (by positivity) (pow_le_pow_left₀ (by positivity) (size n) 2)
  have con (n : ℕ) : Continuous (Y n) := ((h n).smooth 0).continuous
  have vertical (n : ℕ) (t : ℝ) : |V n t| ≤ 1/2 := by
    have b := (norm_snd_le _).trans ((h n).size t)
    rw [Real.norm_eq_abs] at b
    exact b.trans ((sub_le_self _ (by positivity)).trans hd)
  refine circle_limit_with (U := U) (V := V) (c := c) hr ce
    (fun n => (con n).fst) (fun n => (con n).snd)
    (fun n t => congrArg Prod.fst ((h n).period t))
    (fun n t => congrArg Prod.snd ((h n).period t))
    ?_ (fun n => (h n).lip hd) sa ?_ ?_ ?_
  · exact fun n t => (vertical n t).trans (by norm_num)
  · intro n t
    have b : ‖Y (n+1) t - Y n t‖ ≤ a n := ((hn (seq n)).2 t).1.trans (bound n)
    rw [Prod.norm_def,max_le_iff,Prod.fst_sub,Prod.snd_sub,Real.norm_eq_abs,Real.norm_eq_abs] at b
    exact ⟨b.1,b.2,((hn (seq n)).2 t).2.trans (bound n)⟩
  · intro t
    let d := fun n => defect τ s (shift τ s r) (c n) E (embed r (Y n)) t
    have lim : Tendsto d atTop (𝓝 0) := by
      have b (n : ℕ) : ‖d n‖ ≤ s^2 * a n := by
        have hi : 1 ≤ (l n:ℝ) := (le_add_of_nonneg_left (by positivity)).trans (size n)
        refine ((h n).residual t).trans (mul_le_mul_of_nonneg_left ?_ (sq_nonneg s))
        exact (one_div_le_one_div_of_le (by positivity)
          (pow_le_pow_right₀ hi (by norm_num : 2 ≤ 64))).trans (bound n)
      apply squeeze_zero_norm b
      simpa using sa.tendsto_atTop_zero.const_mul (s^2)
    constructor
    · convert (continuous_fst.tendsto _ |>.comp lim).neg using 1
      · funext n
        simp [d,defect,twistStep,embed,U,V,shift,up]
        rw [show (t,r) + Y n t = (t + (Y n t).1,r + (Y n t).2) from rfl]
        ring
      · simp
    · convert (continuous_snd.tendsto _ |>.comp lim).neg using 1
      · funext n
        simp [d,defect,twistStep,embed,U,V,up]
        rw [show (t,r) + Y n t = (t + (Y n t).1,r + (Y n t).2) from rfl]
        ring
      · simp
  · intro u v hu hv
    have lim : TendstoUniformly Y (fun t => (u t,v t)) atTop := by
      apply Metric.tendstoUniformly_iff.mpr
      intro ε he
      filter_upwards [Metric.tendstoUniformly_iff.mp hu ε he,
        Metric.tendstoUniformly_iff.mp hv ε he] with n hn hm t
      rw [Prod.dist_eq,max_lt_iff]
      exact ⟨hn t,hm t⟩
    have sm := uniform_c17 (fun n => (h n).smooth) (fun n => (h n).period)
      (fun n j hj t => ((h n).low j hj t).trans ((sub_le_self _ (by positivity)).trans hd)) lim
    refine ⟨⟨contDiff_id.add sm.fst,sm.snd⟩,?_,?_⟩
    · intro x y
      simp only [add_sub_cancel_left]
      exact le_of_tendsto ((hu.tendsto_at x).sub (hu.tendsto_at y)).abs
        (Eventually.of_forall fun n => (h n).lip hd x y)
    · exact fun t => le_of_tendsto (hv.tendsto_at t).abs
        (Eventually.of_forall fun n => vertical n t)

theorem stage_limit_c17 (hk : 2^64 ≤ k) (hd : δ ≤ 1/2) (hr : r ∈ Icc 2 4)
    (ce : ∀ x : Plane, x.2 ∈ Icc 1 5 → ContinuousAt E x)
    (start : Stage τ s r δ E k 0 0)
    (advance : ∀ l : ℕ, k ≤ l → ∀ Y c, Stage τ s r δ E l Y c →
      ∃ Z b, Stage τ s r δ E (Schedule.nextSize l) Z b ∧
        ∀ t, ‖Z t-Y t‖ ≤ 1/(l:ℝ)^2 ∧ |b-c| ≤ 1/(l:ℝ)^2) :
    CircleSolutionWith (fun H V => ContDiff ℝ 17 H ∧ ContDiff ℝ 17 V) τ s r E := by
  obtain ⟨H,V,b,⟨smooth,_⟩,rest⟩ := stage_limit_graph hk hd hr ce start advance
  exact ⟨H,V,b,smooth,rest⟩

theorem stage_limit_c2 (hk : 2^64 ≤ k) (hd : δ ≤ 1/2) (hr : r ∈ Icc 2 4)
    (ce : ∀ x : Plane, x.2 ∈ Icc 1 5 → ContinuousAt E x)
    (start : Stage τ s r δ E k 0 0)
    (advance : ∀ l : ℕ, k ≤ l → ∀ Y c, Stage τ s r δ E l Y c →
      ∃ Z b, Stage τ s r δ E (Schedule.nextSize l) Z b ∧
        ∀ t, ‖Z t-Y t‖ ≤ 1/(l:ℝ)^2 ∧ |b-c| ≤ 1/(l:ℝ)^2) :
    CircleSolutionWith (fun H V => ContDiff ℝ 2 H ∧ ContDiff ℝ 2 V) τ s r E := by
  obtain ⟨H,V,b,⟨h,v⟩,rest⟩ := stage_limit_c17 hk hd hr ce start advance
  exact ⟨H,V,b,⟨h.of_le (by norm_num),v.of_le (by norm_num)⟩,rest⟩

theorem stage_limit (hk : 2^64 ≤ k) (hd : δ ≤ 1/2) (hr : r ∈ Icc 2 4)
    (ce : ∀ x : Plane, x.2 ∈ Icc 1 5 → ContinuousAt E x)
    (start : Stage τ s r δ E k 0 0)
    (advance : ∀ l : ℕ, k ≤ l → ∀ Y c, Stage τ s r δ E l Y c →
      ∃ Z b, Stage τ s r δ E (Schedule.nextSize l) Z b ∧
        ∀ t, ‖Z t-Y t‖ ≤ 1/(l:ℝ)^2 ∧ |b-c| ≤ 1/(l:ℝ)^2) :
    CircleSolution τ s r E := by
  obtain ⟨H,V,b,_,cv,per,pv,vb,eq⟩ := stage_limit_c2 hk hd hr ce start advance
  exact ⟨H,V,b,cv,per,pv,vb,eq⟩

end PlasmaLean.Circular.Construction.Flow.CircleEquation
