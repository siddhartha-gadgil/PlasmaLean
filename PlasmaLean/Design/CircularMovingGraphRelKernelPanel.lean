/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphRelKernelSample

/-! # Relative-energy panels for the accepted relativistic kernel -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel

open MeasureTheory Set PlasmaLean.Contract
open scoped NNReal

open Fields Real
open scoped RealInnerProductSpace

namespace Kernel

/-- The 2368 relative-energy intervals in N-472. -/
def grid : Finset ℕ := Finset.Ico 256 2624

/-- Left endpoint of a Gaussian comparison panel. -/
def node (i : ℕ) : ℝ := (i:ℝ)/32

/-- Lower endpoint of the widened interval for the true energy. -/
def left (i : ℕ) : ℝ := 0.9997*node i

/-- Common upper endpoint for the Gaussian and physical energies. -/
def right (i : ℕ) : ℝ := node (i+1)

/-- Half-open Gaussian panels assign every internal endpoint exactly once. -/
def panel (i : ℕ) := Ico (node i) (right i)

/-- The gate equals one throughout the widened panel. -/
def lower (i : ℕ) := if 9 ≤ left i ∧ right i ≤ 81 then
  0.9995*sample 52000 2005 (left i) (right i) else 0

/-- Discard incident and relative cutoffs unless the widened panel misses
the accepted relative support altogether. -/
def upper (i : ℕ) := if 8.9 ≤ right i ∧ left i ≤ 81.1 then
  1.0005*sample 52002 2001 (right i) (left i) else 0

/-- Pull the panel constants back to the real relative-energy axis.
The endpoints 8 and 82 are both in panels or gaps with zero upper sample. -/
def step (f : ℕ → ℝ) (x : ℝ) := ∑ i ∈ grid, (panel i).indicator (fun _ => f i) x

variable {i : ℕ} {x : ℝ}

/-- Endpoints are ordered and the widened width is small enough for the sign proof. -/
theorem node_bounds (hi : i ∈ grid) :
    8 ≤ node i ∧ right i ≤ 82 ∧ 0 < left i ∧ left i ≤ node i ∧ node i < right i ∧
    right i ≤ left i+0.1 := by
  obtain ⟨p,q⟩ := Finset.mem_Ico.mp hi
  have a : (256:ℝ) ≤ i := by exact_mod_cast p
  have b : (i:ℝ)+1 ≤ 2624 := by exact_mod_cast Nat.succ_le_of_lt q
  unfold left right node
  push_cast
  refine ⟨?_,?_,?_,?_,?_,?_⟩ <;> linarith only [a,b]

/-- Every panel lies inside the specified half-open range. -/
theorem panel_subset (hi : i ∈ grid) : panel i ⊆ Ico (8:ℝ) 82 :=
  Ico_subset_Ico (node_bounds hi).1 (node_bounds hi).2.1

/-- The widened interval contains the entire Gaussian panel. -/
theorem widen (hi : i ∈ grid) (hx : x ∈ panel i) : x ∈ Icc (left i) (right i) :=
  ⟨(node_bounds hi).2.2.2.1.trans hx.1,hx.2.le⟩

/-- Panel location from the integer part of 32 times the energy. -/
theorem panel_iff (hi : i ∈ grid) : x ∈ panel i ↔ ⌊32*x⌋₊ = i := by
  have p := (Finset.mem_Ico.mp hi).1
  rw [Nat.floor_eq_iff' (by omega : i ≠ 0)]
  unfold panel right node
  rw [mem_Ico]
  push_cast
  constructor <;> rintro ⟨a,b⟩ <;> constructor <;> linarith

/-- Half-open panels cover the entire comparison range. -/
theorem panel_cover (hx : x ∈ Ico (8:ℝ) 82) : ∃ i ∈ grid, x ∈ panel i := by
  let j := ⌊32*x⌋₊
  have l : (j:ℝ) ≤ 32*x := Nat.floor_le (by linarith only [hx.1])
  have r : 32*x < (j:ℝ)+1 := Nat.lt_floor_add_one _
  have a : 255 < j := by exact_mod_cast (show (255:ℝ) < j by linarith only [hx.1,r])
  have b : j < 2624 := by exact_mod_cast (show (j:ℝ) < 2624 by linarith only [hx.2,l])
  have m : j ∈ grid := Finset.mem_Ico.mpr ⟨a,b⟩
  exact ⟨j,m,(panel_iff m).mpr rfl⟩

/-- Exact value at every point of a panel, including its left endpoint. -/
theorem step_eq (f : ℕ → ℝ) (hi : i ∈ grid) (hx : x ∈ panel i) : step f x = f i := by
  rw [step,Finset.sum_eq_single i,indicator_of_mem hx]
  · intro j hj ne
    exact indicator_of_notMem (fun h => ne (((panel_iff hj).mp h).symm.trans
      ((panel_iff hi).mp hx))) _
  · exact fun n => (n hi).elim

/-- Both steps vanish outside the relative-energy comparison panels. -/
theorem step_off (f : ℕ → ℝ) (hx : x ∉ Ico (8:ℝ) 82) : step f x = 0 :=
  Finset.sum_eq_zero fun _ hi => indicator_of_notMem (fun h => hx (panel_subset hi h)) _

/-- The comparison functions are measurable even at panel jumps. -/
theorem step_measurable (f : ℕ → ℝ) : Measurable (step f) := by
  unfold step
  exact Finset.measurable_fun_sum _ fun _ _ => measurable_const.indicator measurableSet_Ico

/-- The two panel constants are ordered and nonnegative, without a numerical sum. -/
theorem panel_order (hi : i ∈ grid) : lower i ∈ Icc 0 (upper i) := by
  obtain ⟨_,_,l,b,c,d⟩ := node_bounds hi
  have q := b.trans c.le
  have r := l.trans_le q
  have w := sample_nonneg (u := 2001) (by norm_num : (0:ℝ) ≤ 52002) r l d
  have ne : 0 ≤ upper i := by
    unfold upper
    split
    · exact mul_nonneg (by norm_num) w
    · exact le_rfl
  unfold lower
  split
  · rename_i v
    rw [upper,ite_eq_left (show 8.9 ≤ right i ∧ left i ≤ 81.1 by
      constructor <;> linarith only [q,v.1,v.2])]
    have s := sample_nonneg (u := 2005) (by norm_num : (0:ℝ) ≤ 52000) l r
      (by linarith only [q])
    have u := sample_bounds l d (by norm_num : (52000:ℝ) ∈ Icc 52000 52002)
      Bosch.nominal_reduced (left_mem_Icc.mpr q) (left_mem_Icc.mpr q)
    exact ⟨mul_nonneg (by norm_num) s,mul_le_mul (by norm_num) (u.1.trans u.2) s (by norm_num)⟩
  · exact ⟨le_rfl,ne⟩

/-- Global pointwise ordering of the two real step functions. -/
theorem step_order (x : ℝ) : step lower x ∈ Icc 0 (step upper x) := by
  by_cases hx : x ∈ Ico (8:ℝ) 82
  · obtain ⟨i,hi,p⟩ := panel_cover hx
    rw [step_eq _ hi p,step_eq _ hi p]
    exact panel_order hi
  · rw [step_off _ hx,step_off _ hx]
    exact ⟨le_rfl,le_rfl⟩

end Kernel

end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel
