/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphRelKernelCheck

/-! # Certification of excess alpha birth per kinetic energy on every widened panel -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric.Matched.Resolved.WallPhysical.Fast.Charged.Panel
open PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn
open Rel.Kernel

open Bosch (Box Ratio)

/-- The last two integer comparisons bound reaction and excess rates per
incident energy. Their worst panels differ. Use the same outward rounding as
the upper relativistic comparison and the lower endpoint of the widened bin. -/
def entry (i : ℕ) (p : Box) : Bool :=
  Nat.ble 1 (den (lo i) (hi i)) &&
  expOk i p.a p.b &&
  (miss i || (kernelHi i p.a).le (Ratio.power (Bosch.digit p.u) 2)) &&
  Nat.ble (p.u*320000) (25924*100000*(9997*i)) &&
  Nat.ble (p.u*(608600*320000 + 2036*(9997*i))) (18947*100000000000*(9997*i))

/-- Every panel of the half-open grid range admits a valid certificate. -/
def Cover (a b : ℕ) : Prop := ∀ i ∈ Finset.Ico a b, ∃ p, entry i p = true

theorem Cover.one (i : ℕ) (p : Box) (h : entry i p = true) : Cover i (i+1) := by
  intro r hr
  rw [Finset.mem_Ico] at hr
  obtain rfl : r = i := by omega
  exact ⟨p,h⟩

theorem Cover.join (i j k : ℕ) (u : Cover i j) (v : Cover j k) : Cover i k := by
  intro r hr
  rw [Finset.mem_Ico] at hr
  by_cases q : r < j
  · exact u r (Finset.mem_Ico.mpr ⟨hr.1,q⟩)
  · exact v r (Finset.mem_Ico.mpr ⟨le_of_not_gt q,hr.2⟩)

/-- Convert the integer checks into simultaneous real upper bounds. -/
theorem entry_sound {i : ℕ} {p : Box} (g : i ∈ grid) (ok : entry i p = true) :
    upper i ≤ 0.25924 * left i ∧
    upper i * (60.86 + 0.2036 * left i) ≤ 18.947 * left i := by
  simp only [entry,Bool.and_eq_true,Bool.or_eq_true] at ok
  obtain ⟨⟨⟨⟨d,e⟩,u⟩,cap⟩,top⟩ := ok
  have up : upper i ≤ Bosch.out p.u := by
    rcases u with zero | b
    · rw [miss_sound zero]
      exact Bosch.out_nn _
    · have t := kernelHi_sound g (Nat.le_of_ble_eq_true d) e b
      unfold upper
      split
      · exact t
      · exact Bosch.out_nn _
  have h : (p.u : ℝ) * 320000 ≤ 25924 * 100000 * (9997 * (i : ℝ)) := by
    exact_mod_cast Nat.le_of_ble_eq_true cap
  have k : (p.u : ℝ) * (608600 * 320000 + 2036 * (9997 * (i : ℝ))) ≤
      18947 * 100000000000 * (9997 * (i : ℝ)) := by
    exact_mod_cast Nat.le_of_ble_eq_true top
  rw [Bosch.out_eq] at up
  unfold left node
  constructor
  · linarith only [up,h]
  · apply le_trans (mul_le_mul_of_nonneg_right up (by positivity))
    linarith only [k]

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric.Matched.Resolved.WallPhysical.Fast.Charged.Panel
