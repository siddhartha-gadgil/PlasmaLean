/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMetricBranch

/-! # Metric energy and the positive azimuthal branch -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.CoilControl.Newton

namespace MetricData
variable (g : MetricData) {t : ℝ} {z : ℝ × ℝ} {p q : ℝ}

def energy (z : ℝ × ℝ) (p q : ℝ) :=
  g.a z*p^2 + 2*g.b z*p*q + g.c z*q^2

theorem complete_square (z : ℝ × ℝ) (p q : ℝ) :
    g.c z * g.energy z p q = (g.b z*p + g.c z*q)^2 + g.det z*p^2 := by
  unfold energy det
  ring

theorem energy_branch (hc : 0 < g.c z) (hd : 0 < g.disc t z p) :
    g.energy z p (-g.H t z p) = g.level t z ∧
    g.b z*p + g.c z*(-g.H t z p) = g.root t z p ∧
    g.a z*p + g.b z*(-g.H t z p) = g.root t z p * g.V t z p := by
  have az : g.b z*p + g.c z*(-g.H t z p) = g.root t z p := by
    rw [H, mul_neg, mul_div_cancel₀ _ hc.ne']
    ring
  refine ⟨?_,az,?_⟩
  · apply mul_left_cancel₀ hc.ne'
    rw [g.complete_square,az,root,Real.sq_sqrt hd.le,disc,sub_add_cancel]
  · have hr : 0 < g.root t z p := Real.sqrt_pos.mpr hd
    unfold H V
    field_simp
    unfold det
    ring

/-- At an energy solution, positive azimuthal speed determines the branch
and the ratio of angular speeds. -/
theorem branch_of_energy (hc : 0 < g.c z) (eq : g.energy z p q = g.level t z)
    (az : 0 < g.b z*p + g.c z*q) :
    g.disc t z p = (g.b z*p + g.c z*q)^2 ∧ 0 < g.disc t z p ∧
    g.root t z p = g.b z*p + g.c z*q ∧ g.H t z p = -q ∧
    g.V t z p = (g.a z*p + g.b z*q) / (g.b z*p + g.c z*q) := by
  have d : g.disc t z p = (g.b z*p + g.c z*q)^2 := by
    rw [disc, ← eq, g.complete_square, add_sub_cancel_right]
  have pos := d.symm ▸ sq_pos_of_pos az
  have r : g.root t z p = g.b z*p + g.c z*q := by
    rw [root,d,Real.sqrt_sq az.le]
  have h : g.H t z p = -q := by
    rw [H,r,div_eq_iff hc.ne']
    ring
  refine ⟨d,pos,r,h,?_⟩
  have v := (g.energy_branch hc pos).2.2
  rw [h,neg_neg,r] at v
  rw [eq_div_iff az.ne',mul_comm,v]

end MetricData
end PlasmaLean.Circular.CoilControl.Newton
