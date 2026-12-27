/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphBurnBoschChannel

/-! # Relative energy of events before the two individual incident windows -/

@[expose] public section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Bosch
open Real Set MeasureTheory


/-- The grid node 776 is 48.5 keV. Negative factors require *lower*
bounds on both the relative kernel and the thermal density. -/
private theorem signed_node {i : ℕ} {p : Box} {w k x : ℝ}
    (a : w ∈ Icc (out p.w) (out p.z)) (b : k ∈ Icc (out p.l) (out p.u))
    (e : x ≤ node (i+1)) :
    (node (i+1)-node i)*(w*(k*(x-48.5))) ≤
      ((packet i p).above - ((packet i p).below:ℝ))/(256*10^20) := by
  have hw := (out_nn _).trans a.1
  have hk := (out_nn _).trans b.1
  have step : 0 ≤ node (i+1)-node i := sub_nonneg.mpr (node_mono (Nat.le_succ i))
  rw [← mul_assoc w k]
  apply le_trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (sub_le_sub e (le_refl (48.5:ℝ))) (mul_nonneg hw hk)) step)
  rcases le_total 776 (i+1) with hi | hi
  · have h : 0 ≤ node (i+1)-48.5 := by
      apply sub_nonneg.mpr
      exact le_trans (by norm_num [node] : 48.5 ≤ node 776) (node_mono hi)
    refine le_trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
      (mul_le_mul a.2 b.2 hk (hw.trans a.2)) h) step) ?_
    simp only [packet,out_eq,node,Nat.sub_eq_zero_of_le hi, Nat.cast_mul,Nat.cast_zero,
      Nat.cast_sub hi,Nat.cast_add,Nat.cast_one,Nat.cast_ofNat]
    exact le_of_eq (by ring)
  · have h : node (i+1)-48.5 ≤ 0 := by
      apply sub_nonpos.mpr
      exact le_trans (node_mono hi) (by norm_num [node] : node 776 ≤ 48.5)
    refine le_trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonpos_right
      (mul_le_mul a.1 b.1 (out_nn _) hw) h) step) ?_
    simp only [packet,out_eq,node,Nat.sub_eq_zero_of_le hi, Nat.cast_mul,Nat.cast_zero,
      Nat.cast_sub hi,Nat.cast_add,Nat.cast_one,Nat.cast_ofNat]
    exact le_of_eq (by ring)

private theorem gate_average {T : ℝ} {k : ℝ → ℝ} (pt : 0 < T)
    (off : ∀ x ∉ Ioo (8:ℝ) 90, k x = 0) :
    average T k = ∫ x in (8:ℝ)..90, gammaWeight (x/T)/T * k x := by
  rw [physical_density pt,intervalIntegral.integral_of_le (by norm_num : (8:ℝ) ≤ 90)]
  refine setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Ioi
    (fun x hx => lt_trans (by norm_num) hx.1) ?_
  intro E hE
  rw [off E (fun z => hE.2 ⟨z.1,z.2.le⟩),mul_zero]


/-- Signed quadrature for the untruncated incident pair with the full
relative-energy gate. -/
theorem event_pivot {c u T : ℝ} {h : ℝ → ℝ}
    (gate : Gate h) (hc : c ∈ Icc 52000 52002) (hm : u ∈ Icc 2001 2005)
    (ht : T ∈ Icc 15 15.01) :
    average T (fun E => rate h c u E * (E-48.5)) ≤ -0.7 := by
  have pt : 0 < T := by linarith [ht.1]
  let f := fun E => gammaWeight (E/T)/T * (rate h c u E * (E-48.5))
  have cf : Continuous f := by
    have ck := rate_continuous gate hc hm
    unfold f gammaWeight
    fun_prop
  have cut : average T (fun E => rate h c u E * (E-48.5)) = ∫ E in (8:ℝ)..90, f E :=
    gate_average pt (fun E hE => by rw [rate_off gate E hE,zero_mul])
  obtain ⟨_,b,ok,s⟩ := covered
  have bnd : ((integrated.above:ℝ)-integrated.below)/(256*10^20) ≤ -0.7 := by
    norm_num [integrated]
  refine cut.trans_le (le_trans ?_ bnd)
  rw [← s Totals.above (fun _ _ => rfl), ← s Totals.below (fun _ _ => rfl),
    Nat.cast_sum,Nat.cast_sum, ← Finset.sum_sub_distrib, Finset.sum_div,
    ← show node 128 = 8 by norm_num [node], ← show node 1440 = 90 by norm_num [node],
    ← intervalIntegral.sum_integral_adjacent_intervals_Ico (by norm_num : 128 ≤ (1440:ℕ))
      (fun i _ => cf.intervalIntegrable (node i) (node (i+1)))]
  apply Finset.sum_le_sum
  intro i hi
  let y := ((packet i (b i)).above - ((packet i (b i)).below:ℝ))/(256*10^20)
  have d : node (i+1)-node i = 1/16 := by simp only [node,Nat.cast_add,Nat.cast_one]; ring
  have eq : (∫ _ in node i..node (i+1), (16*y)) = y := by
    rw [intervalIntegral.integral_const,smul_eq_mul,d]
    ring
  refine (intervalIntegral.integral_mono_on (node_mono (Nat.le_succ i))
    (cf.intervalIntegrable _ _) (intervalIntegrable_const (c := 16*y)) ?_).trans_eq eq
  intro x hx
  obtain ⟨_,k,_,w⟩ := check_sound gate hc hm ht hi hx (ok i hi)
  have hxy : (node (i+1)-node i)*f x ≤ y := signed_node w k hx.2
  rw [d] at hxy
  linarith only [hxy]

/-- With only the relative gate, the rate-weighted relative kinetic
energy has mean strictly below 48.5 keV. No incident mass window here. -/
theorem event_energy {c u T : ℝ} {h : ℝ → ℝ}
    (gate : Gate h) (hc : c ∈ Icc 52000 52002) (hm : u ∈ Icc 2001 2005)
    (ht : T ∈ Icc 15 15.01) :
    average T (fun E => rate h c u E * E) < average T (rate h c u) * 48.5 := by
  have pt : 0 < T := by linarith [ht.1]
  have ck := rate_continuous gate hc hm
  have cw : Continuous (fun x => gammaWeight (x/T)/T) := by unfold gammaWeight; fun_prop
  have p := event_pivot gate hc hm ht
  rw [gate_average pt (fun E hE => by rw [rate_off gate E hE,zero_mul])] at p
  rw [gate_average pt (fun E hE => by rw [rate_off gate E hE,zero_mul]),
    gate_average pt (rate_off gate)]
  have i : IntervalIntegrable (fun x => gammaWeight (x/T)/T * (rate h c u x * x)) volume 8 90 :=
    (cw.mul (ck.mul continuous_id')).intervalIntegrable 8 90 (μ := volume)
  have j : IntervalIntegrable (fun x => gammaWeight (x/T)/T * rate h c u x * 48.5) volume 8 90 :=
    ((cw.mul ck).mul (continuous_const (y := (48.5:ℝ)))).intervalIntegrable 8 90 (μ := volume)
  apply sub_neg.mp
  rw [← intervalIntegral.integral_mul_const,← intervalIntegral.integral_sub i j]
  refine lt_of_eq_of_lt ?_ (lt_of_le_of_lt p (by norm_num))
  apply intervalIntegral.integral_congr
  intro x _
  ring

end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Bosch
