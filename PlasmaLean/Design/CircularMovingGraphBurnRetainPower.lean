/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphBurnRetain

/-! # Sharp incident and daughter energy bounds -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Retain
open MeasureTheory Set Fields
open PlasmaLean.Circular.Construction.Flow.Persist.Burn
open Bosch

abbrev law {T : ℝ} (hT : T ∈ Icc 15 15.01) := (window_filter.cut hT).law
abbrev kernel (T : ℝ) := accepted window (rate accept 52002 (reduced D Tm)) D Tm T
abbrev daughter (T : ℝ) := alphaMean D Tm T A N
abbrev Original {T : ℝ} (hT : T ∈ Icc 15 15.01) (q : ℝ)
    (u v : ℝ → Space → ℝ) (x : ℝ → State) :=
  Cell (law hT) (law hT) q 10 (kernel T) u v (capped T) (capped T) (daughter T) x

variable {T q t : ℝ} {hT : T ∈ Icc 15 15.01}
  {u v : ℝ → Space → ℝ} {x : ℝ → State} (c : Original hT q u v x)
include c

theorem observables (ht : t ∈ I) :
    8*(x t).R ≤ (x t).L ∧ 3540*(x t).R ≤ (x t).Y ∧
      (x t).Y ≤ 3569.1*0.006775 := by
  let ρ := (law hT).prod (law hT)
  let w := events (kernel T) u v t
  have pt : 0 < T := by linarith [hT.1]
  have pq : 0 ≤ q/4 := by linarith [c.d.scale.1]
  have m := c.d.kernel
  have b := c.d.range
  have h : Integrable (kernel T) ρ := .of_bound m.aestronglyMeasurable 16.9
    (ae_of_all _ fun z => by rw [Real.norm_eq_abs,abs_of_nonneg (b z).1]; exact (b z).2)
  obtain ⟨i,n⟩ := event_data c.d ht
  have l (z) : w z ≤ kernel T z :=
    (mul_le_of_le_one_right (mul_nonneg (b z).1 ((c.d.du t ht).2 z.1))
      (c.d.flip.upper ht z.2)).trans (mul_le_of_le_one_right (b z).1 (c.d.upper ht z.1))
  have top (z) : ‖daughter T z‖ ≤ 3900 := by
    rw [Real.norm_eq_abs,abs_of_nonneg (by linarith [(c.birth z).1] : 0 ≤ daughter T z)]
    exact (c.birth z).2
  have iy := i.bdd_mul c.daughter.aestronglyMeasurable (ae_of_all _ top)
  have jy := h.bdd_mul c.daughter.aestronglyMeasurable (ae_of_all _ top)
  have ic := i.bdd_mul ((c.first.measurable.comp measurable_fst).add
    (c.second.measurable.comp measurable_snd)).aestronglyMeasurable
    (c:=400) (ae_of_all _ fun z =>
      (norm_add_le _ _).trans (by simp only [Function.comp_apply]; linarith [c.first.bound z.1, c.second.bound z.2]))
  rw [c.reaction t ht,c.energy t ht,c.alpha t ht]
  refine ⟨?_,?_,?_⟩
  · unfold spent eventRate
    rw [mul_left_comm]
    apply mul_le_mul_of_nonneg_left _ pq
    rw [← integral_const_mul]
    refine integral_mono (i.const_mul _) ic ?_
    intro z
    by_cases e : kernel T z = 0
    · simp only [e,zero_mul,mul_zero,le_refl]
    apply mul_le_mul_of_nonneg_right _ (n z)
    have a := incident_support pt window_off e
    change (8:ℝ) ≤ capped T z.1+capped T z.2
    rw [← a.2,nominal_mass.incident_eq pt]
    have pos : 0 ≤ center D Tm (physicalPair D Tm T z) := by
      have d := nominal_mass.hd
      have g := nominal_mass.ht
      unfold center
      positivity
    have re : 8 < relative D Tm (physicalPair D Tm T z) := by
      by_contra r
      apply e
      unfold kernel accepted
      rw [rate_off accept_gate _ (fun s => r s.1),mul_zero]
    linarith
  · unfold spent eventRate
    rw [mul_left_comm]
    apply mul_le_mul_of_nonneg_left _ pq
    rw [← integral_const_mul]
    exact integral_mono (i.const_mul 3540) iy fun z =>
      mul_le_mul_of_nonneg_right (daughter_floor pt z) (n z)
  · obtain ⟨a,ex⟩ := nominal_excess hT
    have k : (∫ z, daughter T z*kernel T z ∂ρ) =
        (3500+a)*(∫ z, kernel T z ∂ρ) := by
      have h0 := ex.centered
      have j : (fun z => kernel T z*(daughter T z-3500-a)) =
          fun z => daughter T z*kernel T z-(3500+a)*kernel T z := by funext; ring
      change (∫ z, kernel T z*(daughter T z-3500-a) ∂ρ) = 0 at h0
      rw [j,integral_sub jy (h.const_mul _),integral_const_mul] at h0
      exact sub_eq_zero.mp h0
    have cmp := integral_mono iy jy fun z => mul_le_mul_of_nonneg_left (l z)
      (by linarith [(c.birth z).1] : 0 ≤ daughter T z)
    rw [k] at cmp
    refine le_trans (mul_le_mul_of_nonneg_left cmp pq) ?_
    rw [mul_left_comm]
    apply mul_le_mul (by linarith [ex.mean.2]) _ (mul_nonneg pq (integral_nonneg
      fun z => (b z).1)) (by norm_num)
    exact (mul_le_mul (by linarith [c.d.scale.2] : q/4 ≤ 0.01/4)
      c.d.average.2.le (integral_nonneg fun z => (b z).1) (by norm_num)).trans (by norm_num)


theorem retained_bounds (ht : t ∈ I) : (project (x t)).Bounds := by
  have r := c.source.pulse.bounds t ht
  obtain ⟨_,y,z⟩ := observables c ht
  have sub : Icc 0 t ⊆ I := Icc_subset_Icc_right ht.2
  have hi : (x t).WF < 6.05 := by
    have a := stock_comparison (W:=fun t => -(x t).WF) (Y:=fun t => -(x t).Y)
      (by norm_num : (0:ℝ) < 4) (by simp [c.empty.2]) ht.1
      (fun s hs => by
        convert (c.rates s (sub hs)).stock.neg using 1
        ring) (a:=-(3569.1*0.006775)) (fun s hs => neg_le_neg (observables c (sub hs)).2.2)
    linarith only [a,Real.exp_pos (-(4*t))]
  have lo : 8*(x t).b ≤ (x t).lost := by
    let f := fun s => (x s).lost-8*(x s).b
    have df (s) (hs : s ∈ Icc 0 t) :
        HasDerivAt f ((x s).L-8*(x s).R) s :=
      (c.rates s (sub hs)).fuel.sub ((c.rates s (sub hs)).burn.const_mul 8)
    have mono : MonotoneOn f (Icc 0 t) := by
      apply monotoneOn_of_deriv_nonneg (convex_Icc ..)
      · exact fun s hs => (df s hs).continuousAt.continuousWithinAt
      · exact fun s hs => (df s (interior_subset hs)).differentiableAt.differentiableWithinAt
      · intro s hs
        rw [(df s (interior_subset hs)).deriv]
        exact sub_nonneg.mpr (observables c (sub (interior_subset hs))).1
    have o := mono (left_mem_Icc.mpr ht.1) (right_mem_Icc.mpr ht.1) ht.1
    simpa [f,c.initial.1,c.initial.2.2] using o
  exact ⟨r.burn,r.fast,sub_nonneg.mpr (by
    change (x t).fast ≤ (x t).b
    linarith [r.ash.1,r.stock]),⟨r.alpha.1,hi⟩,⟨lo,r.lost.2⟩,r.rate,⟨y,z⟩,r.charge,r.density⟩

end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Retain
