/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphBurnBoschSums
public import PlasmaLean.Design.CircularMovingGraphBurnCalibrateSmooth

/-! # A continuous accepted channel and its certified energy moments -/

@[expose] public section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Bosch
open Real Set


open MeasureTheory Filter Topology
open scoped ContDiff

noncomputable def accept (E : ℝ) := smoothTransition (E-8) * smoothTransition (90-E)

theorem accept_smooth : ContDiff ℝ ∞ accept :=
  (smoothTransition.contDiff.comp (contDiff_id.sub contDiff_const)).mul
    (smoothTransition.contDiff.comp (contDiff_const.sub contDiff_id))

theorem accept_gate : Gate accept where
  continuous := accept_smooth.continuous
  range x := ⟨mul_nonneg (smoothTransition.nonneg _) (smoothTransition.nonneg _),
    (mul_le_of_le_one_right (smoothTransition.nonneg _) (smoothTransition.le_one _)).trans
      (smoothTransition.le_one _)⟩
  plateau x hx := by
    obtain ⟨l,r⟩ := hx
    unfold accept
    rw [smoothTransition.one_of_one_le (by linarith : 1 ≤ x-8),
      smoothTransition.one_of_one_le (by linarith : 1 ≤ 90-x),one_mul]
  off x hx := by
    unfold accept
    by_cases ht : 8 < x
    · have h : 90 ≤ x := le_of_not_gt fun a => hx ⟨ht,a⟩
      rw [smoothTransition.zero_of_nonpos (by linarith : 90-x ≤ 0),mul_zero]
    · rw [smoothTransition.zero_of_nonpos (by linarith : x-8 ≤ 0),zero_mul]

lemma grid_point {x : ℝ} (hx : x ∈ Icc 8 90) :
    ∃ i ∈ grid, x ∈ Icc (node i) (node (i+1)) := by
  obtain ⟨l,u⟩ := hx
  by_cases endpt : x = 90
  · subst x
    exact ⟨1439,Finset.mem_Ico.mpr ⟨by norm_num,by norm_num⟩, by norm_num [node]⟩
  let i := ⌊16*x⌋₊
  have low : (i:ℝ) ≤ 16*x := Nat.floor_le (by linarith)
  have top : 16*x < (i:ℝ)+1 := Nat.lt_floor_add_one _
  have hi : 128 ≤ i := by
    have : (127:ℝ) < i := by linarith
    exact_mod_cast this
  have hj : i < 1440 := by
    have : (i:ℝ) < 1440 := by linarith [lt_of_le_of_ne u endpt]
    exact_mod_cast this
  refine ⟨i,Finset.mem_Ico.mpr ⟨hi,hj⟩,?_⟩
  unfold node
  push_cast
  constructor <;> linarith

variable {c u T : ℝ} {h : ℝ → ℝ}

lemma rate_band (gate : Gate h) (hc : c ∈ Icc 52000 52002)
    (hm : u ∈ Icc 2001 2005) {x : ℝ} (hx : x ∈ Icc 8 90) :
    0 < denominator x x ∧ rate h c u x ∈ Icc 0 16.9 := by
  obtain ⟨i,hi,e⟩ := grid_point hx
  obtain ⟨p,f,_⟩ := scalar_sums
  obtain ⟨d,y,z,_⟩ := check_sound gate hc hm (T := 15) (by norm_num) hi e (f i hi)
  exact ⟨d,(out_nn _).trans y.1,y.2.trans z⟩

lemma rate_off (gate : Gate h) (x : ℝ) (hx : x ∉ Ioo (8:ℝ) 90) : rate h c u x = 0 := by
  rw [rate, gate.off x hx, zero_mul]

lemma rate_bounded (gate : Gate h) (hc : c ∈ Icc 52000 52002)
    (hm : u ∈ Icc 2001 2005) (x : ℝ) : rate h c u x ∈ Icc 0 16.9 := by
  by_cases hx : x ∈ Ioo (8:ℝ) 90
  · exact (rate_band gate hc hm (Ioo_subset_Icc_self hx)).2
  · rw [rate_off gate x hx]
    norm_num

lemma rate_continuous (gate : Gate h) (hc : c ∈ Icc 52000 52002)
    (hm : u ∈ Icc 2001 2005) : Continuous (rate h c u) := by
  apply continuous_iff_continuousAt.mpr
  intro E
  by_cases he : E ∈ Icc (8:ℝ) 90
  · have d := (rate_band gate hc hm he).1
    have px : 0 < E := by linarith [he.1]
    have pu : 0 < u := by linarith [hm.1]
    apply (gate.continuous.continuousAt).mul
    unfold raw numerator gamow speed
    apply ContinuousAt.div
    · fun_prop (disch := positivity)
    · unfold denominator
      fun_prop
    · positivity
  · have eq : rate h c u =ᶠ[𝓝 E] fun _ => 0 := by
      filter_upwards [isClosed_Icc.isOpen_compl.mem_nhds he] with x hx
      exact rate_off gate x (fun z => hx (Ioo_subset_Icc_self z))
    exact continuousAt_const.congr eq.symm

open Fields

/-- The accepted law meets the numerical inputs of the burn theorem for all
allowed coefficients, reduced masses and launch temperatures. -/
theorem moments {d t : ℝ} (hd : 0 < d) (ht : 0 < t) (hT : T ∈ Icc 15 15.01)
    (gate : Gate h) (hc : c ∈ Icc 52000 52002) (hm : u ∈ Icc 2001 2005) :
    let μ := (window_filter.cut hT).law
    let g := accepted window (rate h c u) d t T
    Measurable g ∧ (∀ z, g z ∈ Icc 0 16.9) ∧
    (∫ z, g z ∂μ.prod μ) ∈ Ico 2.54 2.71 ∧
    (∫ z, g z ^ 2 ∂μ.prod μ) ≤ 27 ∧
    (∫ z, (capped T z.1 + capped T z.2) * g z ∂μ.prod μ) ≤ 191 := by
  obtain ⟨b,ok,l,r,s,y⟩ := scalar_sums
  have ck := rate_continuous gate hc hm
  refine ⟨?_,panel_launch (a := node) (m := 128) (n := 1440)
    (kl := fun i => out (b i).l) (ku := fun i => out (b i).u)
    (wl := fun i => out (b i).w) (wu := fun i => out (b i).z)
    window_filter hd ht hT ck (rate_bounded gate hc hm) (rate_off gate)
    (by norm_num) (by norm_num [node]) (by norm_num [node]) node_mono ?_ l r s y⟩
  · have cw := window_smooth.continuous
    have p := (physicalPair d t T).continuous_of_finiteDimensional
    unfold accepted energyAt relative
    fun_prop
  · intro i hi
    refine ⟨out_nn _,out_nn _,?_⟩
    intro E he
    obtain ⟨_,k,_,w⟩ := check_sound gate hc hm hT hi he (ok i hi)
    exact ⟨k,w⟩

end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Bosch
