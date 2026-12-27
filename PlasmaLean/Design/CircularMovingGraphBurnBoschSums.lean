/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphBurnBoschCertificate

/-! # From integer totals to the four scalar quadrature bounds -/

@[expose] public section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Bosch
open Real Set


abbrev grid : Finset ℕ := Finset.Ico 128 1440

theorem scalar_sums :
    ∃ b : ℕ → Box, (∀ i ∈ grid, check i (b i) = true) ∧
    2.541 ≤ ∑ i ∈ grid, (node (i+1)-node i) * (out (b i).w * out (b i).l) ∧
    (∑ i ∈ grid, (node (i+1)-node i) * (out (b i).z * out (b i).u)) ≤ 2.701 ∧
    (∑ i ∈ grid, (node (i+1)-node i) * (out (b i).z * out (b i).u^2)) ≤ 26.96 ∧
    (∑ i ∈ grid, (node (i+1)-node i) *
      (out (b i).z * (out (b i).u * (node (i+1) + 3*15.01/2)))) ≤ 190.5 := by
  obtain ⟨_, b, h, s⟩ := covered
  refine ⟨b,h,?_,?_,?_,?_⟩
  · have bnd : 2.541 ≤ (integrated.low:ℝ)/(16*10^20) := by norm_num [integrated]
    refine bnd.trans_eq ?_
    rw [← s Totals.low (fun _ _ => rfl), Nat.cast_sum, Finset.sum_div]
    refine Finset.sum_congr rfl ?_
    intro i _
    simp only [packet,out_eq,node,Nat.cast_mul,Nat.cast_add,Nat.cast_one]
    ring
  · have bnd : (integrated.high:ℝ)/(16*10^20) ≤ 2.701 := by norm_num [integrated]
    refine le_trans (le_of_eq ?_) bnd
    rw [← s Totals.high (fun _ _ => rfl), Nat.cast_sum, Finset.sum_div]
    refine Finset.sum_congr rfl ?_
    intro i _
    simp only [packet,out_eq,node,Nat.cast_mul,Nat.cast_add,Nat.cast_one]
    ring
  · have bnd : (integrated.sq:ℝ)/(16*10^30) ≤ 26.96 := by norm_num [integrated]
    refine le_trans (le_of_eq ?_) bnd
    rw [← s Totals.sq (fun _ _ => rfl), Nat.cast_sum, Finset.sum_div]
    refine Finset.sum_congr rfl ?_
    intro i _
    simp only [packet,out_eq,node,Nat.cast_mul,Nat.cast_add,Nat.cast_one,Nat.cast_pow]
    ring
  · have bnd : (integrated.fuel:ℝ)/(16*10^20*400) ≤ 190.5 := by norm_num [integrated]
    refine le_trans (le_of_eq ?_) bnd
    rw [← s Totals.fuel (fun _ _ => rfl), Nat.cast_sum, Finset.sum_div]
    refine Finset.sum_congr rfl ?_
    intro i _
    simp only [packet,out_eq,node,Nat.cast_mul,Nat.cast_add,Nat.cast_one,Nat.cast_ofNat]
    ring

end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Bosch
