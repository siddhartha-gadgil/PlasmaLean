/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularSweepLaunch

/-! # Spatial separation of suspended section curves -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist

open Set Filter Topology Fields Real Vacuum Axis Forms Contract



theorem sweep_apart {V : Set Space} {B : Space → Space} {Z Z' : ℝ → Plane} {α β : ℝ}
    (vac : VacuumField V B) (tx : ∀ u, Travels V B (2*π) (Z u))
    (ty : ∀ u, Travels V B (2*π) (Z' u)) (apart : Disjoint (range Z) (range Z')) (k : ℤ)
    (px : ∀ x t, 0 < 1+(suspend (track B) Z α x t).1)
    (py : ∀ x t, 0 < 1+(suspend (track B) Z' β x t).1) :
    Disjoint (range (torusMap (fun x t => 1+(suspend (track B) Z α (k*t-x) t).1)
      (fun x t => (suspend (track B) Z α (k*t-x) t).2)))
      (range (torusMap (fun x t => 1+(suspend (track B) Z' β (k*t-x) t).1)
      (fun x t => (suspend (track B) Z' β (k*t-x) t).2))) := by
  rw [Set.disjoint_left]
  rintro _ ⟨⟨x,t⟩,rfl⟩ ⟨⟨y,u⟩,eq⟩
  obtain ⟨hr,hz,n,hn⟩ := (cylPoint_eq_iff_of_pos (px (k*t-x) t) (py (k*u-y) u)
    (φ := t) (φ' := u) (z := (suspend (track B) Z α (k*t-x) t).2)
    (z' := (suspend (track B) Z' β (k*u-y) u).2)).mp eq.symm
  have same : suspend (track B) Z α (k*t-x) t = suspend (track B) Z' β (k*u-y) u :=
    Prod.ext (add_left_cancel hr) hz
  have per : Function.Periodic turnAngle (2*π) := by
    intro s
    simp only [turnAngle,toIcoMod_add_right]
  have turn : turnAngle u = turnAngle t := by
    rw [hn,mul_comm (2*π),← zsmul_eq_mul]
    exact per.zsmul n t
  unfold suspend at same
  rw [turn] at same
  have hit := track_injective vac (tx _) (ty _) (Ioo_subset_Icc_self (turn_open t)) same
  exact Set.disjoint_left.mp apart (mem_range_self _) ⟨_,hit.symm⟩

end PlasmaLean.Circular.Construction.Flow.Persist
