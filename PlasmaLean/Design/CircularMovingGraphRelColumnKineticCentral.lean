/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelColumnKineticLocal

/-! # Product tests for local three-dimensional kinetic limits -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Column
open Fields MeasureTheory Set Filter Topology Metric MaxwellGroup Flight Flight.Species Average
open Kernel.Local.Reaction Planar
open scoped RealInnerProductSpace ContDiff NNReal ENNReal

variable {T e L b : ℝ} {d : Calibrated} {P : Parameters} {ν : Fin 6 → Space → ℝ}
    {E B : ℝ × Space → Space} {u₀ : Space → Cell} {g : Fin 6 → Spacetime → Space → ℝ}
    {ψ : ℝ × Space → ℝ} {f : Species.Momentum → ℝ}

/-- Vacuum outside the axial interval permits arbitrary normal extent of a test. -/
theorem ProductLaw.central (h : ProductLaw 1 (b-1/4) T e L d P ν E B u₀ g) (p : 2 < b)
    {E' B' : ℝ × ℝ → Space} {U : ℝ → Cell}
    (j : ∀ᵐ z ∂strip T, Cylinder b z.2 →
      E z = E' (z.1,z.2 2) ∧ B z = B' (z.1,z.2 2))
    (a : ∀ᵐ x, Cylinder b x → u₀ x = U (x 2))
    (off : ∀ᵐ z ∂strip T, ‖lateral z.2‖ ≤ 1 → b-2 < |z.2 2| →
      cellsOf L g (WithLp.toLp 2 z) = 0)
    (vac : ∀ᵐ x, ‖lateral x‖ ≤ 1 → b-2 < |x 2| → u₀ x = 0 ∧ U (x 2) = 0) :
    Tested3 T e L d P ν E' B' U g := by
  intro f hf ψ c k endp lat
  obtain ⟨φ,v,w,r,s,loc,far⟩ := cylinder_cutoff p c k endp
  apply (h f hf φ v w r s).replace
  · filter_upwards [j,off] with z hz vz
    by_cases x : ‖lateral z.2‖ ≤ 1
    · by_cases y : |z.2 2| ≤ b-2
      · obtain ⟨a,b⟩ := hz ⟨x,y⟩
        have e := loc z ⟨x,y⟩
        simp only [transport3,e.eq_of_nhds,e.fderiv_eq,a,b]
      simp only [vz x (not_le.mp y),transport3,zero_integral,zero_mul]
    have u := lateral_off lat x
    rw [transport3_off (far z u),transport3_off (E:=fun y => E' (y.1,y.2 2))
      (B:=fun y => B' (y.1,y.2 2)) u]
  · filter_upwards [a,vac] with x hx vx
    by_cases y : ‖lateral x‖ ≤ 1
    · by_cases z : |x 2| ≤ b-2
      · rw [hx ⟨y,z⟩,(loc (0,x) ⟨y,z⟩).eq_of_nhds]
      obtain ⟨i,l⟩ := vx y (not_le.mp z)
      simp only [i,l,zero_integral,zero_mul]
    have u := lateral_off lat (z:=(0,x)) y
    simp only [(far _ u).eq_of_nhds,u.eq_of_nhds,Pi.zero_apply,mul_zero]
  filter_upwards [off] with z vz
  by_cases x : ‖lateral z.2‖ ≤ 1
  · by_cases y : |z.2 2| ≤ b-2
    · rw [(loc z ⟨x,y⟩).eq_of_nhds]
    simp only [vz x (not_le.mp y),zero_rawMoment,zero_mul]
  have u := lateral_off lat x
  simp only [(far z u).eq_of_nhds,u.eq_of_nhds,Pi.zero_apply,mul_zero]

end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Column
