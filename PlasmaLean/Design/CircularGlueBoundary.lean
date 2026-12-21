/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularInward
public import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension

/-! # Gluing the oriented defining functions of a compact boundary -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Boundary
open Set Filter Topology

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {U : Set E}

private def PositiveAt (U : Set E) (x v : E) : Prop :=
  ∀ f : E → ℝ, ContDiffAt ℝ 2 f x → f x = 0 → fderiv ℝ f x ≠ 0 →
    (∀ᶠ y in 𝓝 x, 0 < f y ↔ y ∈ U) → 0 < fderiv ℝ f x v

private theorem localized (op : IsOpen U) {x : E} {f : E → ℝ}
    (cf : ContDiffAt ℝ 2 f x) (nf : fderiv ℝ f x ≠ 0)
    (sg : ∀ᶠ y in 𝓝 x, (0 < f y ↔ y ∈ U) ∧ (0 ≤ f y ↔ y ∈ closure U)) :
    ∃ (g : E → ℝ) (s : Set E), ContDiff ℝ 2 g ∧ s ∈ 𝓝 x ∧
      (∀ y ∈ closure U, 0 ≤ g y) ∧ (∀ y ∉ U, g y ≤ 0) ∧
      ∀ y ∈ frontier U, ∀ v, PositiveAt U y v →
        0 ≤ fderiv ℝ g y v ∧ (y ∈ s → 0 < fderiv ℝ g y v) := by
  have ev := (cf.eventually (by norm_num)).and
    (((cf.continuousAt_fderiv (by norm_num)).eventually_ne nf).and sg.eventually_nhds)
  obtain ⟨b,sub,_,cb,rb,one⟩ := exists_contDiff_tsupport_subset (n := 2)
    (show {y | ContDiffAt ℝ 2 f y ∧ fderiv ℝ f y ≠ 0 ∧
      ∀ᶠ z in 𝓝 y, (0 < f z ↔ z ∈ U) ∧ (0 ≤ f z ↔ z ∈ closure U)} ∈ 𝓝 x from ev)
  have c : ContDiff ℝ 2 b := by simpa using cb
  have nn (y) := (rb (mem_range_self y)).1
  have zero (y) (hy : y ∉ tsupport b) : b * f =ᶠ[𝓝 y] (fun _ => 0) := by
    filter_upwards [notMem_tsupport_iff_eventuallyEq.mp hy] with z hz
    simp [show b z = 0 from hz]
  refine ⟨b * f,{y | 0 < b y},?_,c.continuous.continuousAt.eventually
    (Ioi_mem_nhds (show 0 < b x by rw [one]; exact zero_lt_one)),?_,?_,?_⟩
  · rw [contDiff_iff_contDiffAt]
    intro y
    by_cases hy : y ∈ tsupport b
    · exact c.contDiffAt.mul (sub hy).1
    exact contDiffAt_const.congr_of_eventuallyEq (zero y hy)
  · intro y hy
    by_cases h : y ∈ tsupport b
    · exact mul_nonneg (nn y) ((sub h).2.2.self_of_nhds.2.mpr hy)
    exact (zero y h).self_of_nhds.ge
  · intro y hy
    by_cases h : y ∈ tsupport b
    · exact mul_nonpos_of_nonneg_of_nonpos (nn y)
        (le_of_not_gt fun a => hy ((sub h).2.2.self_of_nhds.1.mp a))
    exact (zero y h).self_of_nhds.le
  intro y hy v pos
  by_cases h : y ∈ tsupport b
  · obtain ⟨d,n,p⟩ := sub h
    rw [frontier,op.interior_eq] at hy
    have z : f y = 0 := le_antisymm (le_of_not_gt fun a => hy.2 (p.self_of_nhds.1.mp a))
      (p.self_of_nhds.2.mpr hy.1)
    have q := pos f d z n (p.mono fun _ a => a.1)
    rw [fderiv_mul (c.differentiable (by norm_num) y) (d.differentiableAt (by norm_num)),
      z,zero_smul,add_zero,smul_apply,smul_eq_mul]
    exact ⟨mul_nonneg (nn y) q.le,fun a => mul_pos a q⟩
  rw [(zero y h).fderiv_eq, fderiv_const_apply]
  refine ⟨le_rfl,fun a => False.elim (h ?_)⟩
  exact subset_closure (show y ∈ Function.support b from (show 0 < b y from a).ne')

/-- A finite sum of oriented boundary patches fixes the differential. Squares
of smooth functions supported exactly on the two open sides fix the signs
away from the patches without changing any boundary differential. -/
theorem glue (op : IsOpen U) (cp : IsCompact (closure U))
    (patch : ∀ x ∈ frontier U, ∃ f : E → ℝ, ContDiffAt ℝ 2 f x ∧ f x = 0 ∧
      fderiv ℝ f x ≠ 0 ∧ ∀ᶠ y in 𝓝 x, (0 < f y ↔ y ∈ U) ∧ (0 ≤ f y ↔ y ∈ closure U)) :
    ∃ r : E → ℝ, ContDiff ℝ 2 r ∧ (∀ x, 0 < r x ↔ x ∈ U) ∧
      (∀ x, 0 ≤ r x ↔ x ∈ closure U) ∧ ∀ x, r x = 0 → fderiv ℝ r x ≠ 0 := by
  classical
  choose! f cf zf nf sign using patch
  choose! g s cg ns nn np good using fun x hx =>
    localized op (cf x hx) (nf x hx) (sign x hx)
  obtain ⟨t,ht,cover⟩ := (cp.of_isClosed_subset isClosed_frontier frontier_subset_closure
    ).elim_nhds_subcover s ns
  obtain ⟨a,sa,ca,_⟩ := op.exists_contDiff_support_eq (n := 2)
  obtain ⟨b,sb,cb,_⟩ := isClosed_closure.isOpen_compl.exists_contDiff_support_eq
    (s := (closure U)ᶜ) (n := 2)
  have da : ContDiff ℝ 2 a := by simpa using ca
  have db : ContDiff ℝ 2 b := by simpa using cb
  let G := fun y => ∑ i ∈ t, g i y
  have cG : ContDiff ℝ 2 G := ContDiff.sum fun i hi => cg i (ht i hi)
  let r := fun y => G y + a y * a y - b y * b y
  have az (y) : a y ≠ 0 ↔ y ∈ U := by rw [← Function.mem_support,sa]
  have bz (y) : b y ≠ 0 ↔ y ∉ closure U := by rw [← Function.mem_support,sb]; rfl
  have plus (y) : 0 < r y ↔ y ∈ U := by
    constructor
    · intro h
      by_contra out
      have n : G y ≤ 0 := Finset.sum_nonpos fun i hi => np i (ht i hi) y out
      unfold r at h
      rw [not_ne_iff.mp (mt (az y).mp out)] at h
      nlinarith [sq_nonneg (b y)]
    · intro h
      have n : 0 ≤ G y := Finset.sum_nonneg fun i hi => nn i (ht i hi) y (subset_closure h)
      unfold r
      rw [not_ne_iff.mp (mt (bz y).mp (not_not.mpr (subset_closure h)))]
      nlinarith [sq_pos_of_ne_zero ((az y).mpr h)]
  have ge (y) : 0 ≤ r y ↔ y ∈ closure U := by
    constructor
    · intro h
      by_contra out
      have m := mt (show y ∈ U → y ∈ closure U from fun a => subset_closure a) out
      have n : G y ≤ 0 := Finset.sum_nonpos fun i hi => np i (ht i hi) y m
      unfold r at h
      rw [not_ne_iff.mp (mt (az y).mp m)] at h
      nlinarith [sq_pos_of_ne_zero ((bz y).mpr out)]
    · intro h
      have n : 0 ≤ G y := Finset.sum_nonneg fun i hi => nn i (ht i hi) y h
      unfold r
      rw [not_ne_iff.mp (mt (bz y).mp (not_not.mpr h))]
      nlinarith [sq_nonneg (a y)]
  refine ⟨r,(cG.add (da.mul da)).sub (db.mul db),plus,ge,?_⟩
  intro y hy
  have inside := (ge y).mp hy.ge
  have out := mt (plus y).mpr (not_lt_of_ge hy.le)
  have fr : y ∈ frontier U := by rw [frontier,op.interior_eq]; exact ⟨inside,out⟩
  obtain ⟨v,hv⟩ := inward (U := U) ⟨f y,cf y fr,zf y fr,nf y fr,
    (sign y fr).mono fun _ a => a.1⟩
  obtain ⟨i,hi,hs⟩ := mem_iUnion₂.mp (cover fr)
  have pos : 0 < fderiv ℝ G y v := by
    unfold G
    rw [fderiv_fun_sum (fun j hj => (cg j (ht j hj)).differentiable (by norm_num) y),
      sum_apply]
    exact Finset.sum_pos' (fun j hj => (good j (ht j hj) y fr v hv).1)
      ⟨i,hi,(good i (ht i hi) y fr v hv).2 hs⟩
  have a' := da.differentiable (by norm_num) y
  have b' := db.differentiable (by norm_num) y
  have g' := cG.differentiable (by norm_num) y
  change fderiv ℝ (G + a * a - b * b) y ≠ 0
  rw [fderiv_sub (g'.add (a'.mul a')) (b'.mul b'),fderiv_add g' (a'.mul a'),
    fderiv_mul a' a',fderiv_mul b' b',not_ne_iff.mp (mt (az y).mp out),
    not_ne_iff.mp (mt (bz y).mp (not_not.mpr inside))]
  simp only [zero_smul,add_zero,sub_zero]
  intro h
  rw [h] at pos
  exact lt_irrefl _ pos

end PlasmaLean.Circular.Boundary
