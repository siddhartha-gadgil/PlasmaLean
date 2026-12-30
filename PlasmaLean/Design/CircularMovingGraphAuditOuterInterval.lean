/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphAuditOuterReality
public import PlasmaLean.Design.CircularJumpSides

/-! # An auxiliary retained interval for uniform pressure estimates -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.CoilControl.Newton
open Set Filter Topology Fields MeasureTheory Real Metric
open scoped Interval

namespace OuterAudit

def auxiliary (η γ : ℝ) := min γ (min η 1 / 2048)

theorem auxiliary_bounds {η γ : ℝ} (pe : 0 < η) (pg : 0 < γ) :
    0 < auxiliary η γ ∧ auxiliary η γ ≤ γ ∧ auxiliary η γ ≤ 1 := by
  unfold auxiliary
  exact ⟨by positivity,min_le_left _ _,
    (min_le_right _ _).trans (by linarith [min_le_right η (1:ℝ)])⟩

theorem smaller {η γ : ℝ} (le : γ ≤ η) : retained η 3 ⊆ retained γ 3 :=
  fun _ hi n hn k => (div_le_div_of_nonneg_right le (by positivity)).trans (hi n hn k)

/-- The auxiliary retained set always contains a partner for the central
frequency. A real graph at an isolated endpoint of the requested set can
therefore be obtained from a pencil using the larger auxiliary set. -/
theorem partner {η γ a δ : ℝ} (pe : 0 < η) (pg : 0 < γ) (pd : 0 < δ)
    (ha : a ∈ retained η 3) :
    ∃ x ∈ threeWindow (auxiliary η γ) δ a, a < x := by
  let g := auxiliary η γ
  obtain ⟨p,_,le⟩ := auxiliary_bounds pe pg
  have cap : 2048*g ≤ min η 1 := by
    linarith [show g ≤ min η 1 / 2048 from min_le_right _ _]
  have sz := sum_blocks pe ha pd p (cap.trans (min_le_left _ _)) (cap.trans (min_le_right _ _))
    (fun _ hn => block_bound pd p le hn)
  have n : ¬ Ioo a (a+δ) ⊆ discarded a δ g 3 := by
    intro i
    have w := (measure_mono i).trans sz
    rw [Real.volume_Ioo,add_sub_cancel_left] at w
    exact (not_lt_of_ge w) ((ENNReal.ofReal_lt_ofReal_iff pd).mpr (half_lt_self pd))
  obtain ⟨x,⟨l,h⟩,ne⟩ := not_subset.mp n
  have m : |x-a| ≤ δ := by rw [abs_of_pos (sub_pos.mpr l)]; linarith
  exact ⟨x,⟨Classical.byContradiction fun bad => ne ⟨m,bad⟩,m⟩,l⟩

theorem width {a b x y f D δ : ℝ} (p : 2*δ + |a-b| ≤ D)
    (u : |x-a| ≤ δ) (v : |y-a| ≤ δ) (w : |f-b| ≤ δ) :
    x-y ≤ D ∧ |y-f| ≤ D ∧ |x-f| ≤ D := by
  rw [abs_le] at u v w
  have := le_abs_self (a-b)
  have := neg_le_abs (a-b)
  exact ⟨by linarith [abs_nonneg (a-b)],by rw [abs_le]; constructor <;> linarith,
    by rw [abs_le]; constructor <;> linarith⟩

end OuterAudit
end PlasmaLean.Circular.CoilControl.Newton
