/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularStressTensor

/-! # Stress jump tangent to the pressure interface -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Stress
open Fields Vacuum

open PolynomialField Design.RationalStellarator Forms Contract Rotation Harmonic Axis Control
open scoped InnerProductSpace

theorem row_jump {L : Plane →L[ℝ] Space} {b c : Space} {μ p q : ℝ} (pm : 0 < μ)
    (jump : ‖c‖^2 = ‖b‖^2 + 2*μ*(p-q)) (tb : ∃ u, L u = b) (tc : ∃ v, L v = c)
    (v : Space) : ∃ u, L u = row μ p v b - row μ q v c := by
  obtain ⟨u,hu⟩ := tb
  obtain ⟨w,hw⟩ := tc
  have eq : q + ‖c‖^2/(2*μ) = p + ‖b‖^2/(2*μ) := by
    rw [jump]
    field_simp
    ring
  refine ⟨(⟪v,c⟫_ℝ/μ) • w - (⟪v,b⟫_ℝ/μ) • u,?_⟩
  rw [map_sub,map_smul,map_smul,hu,hw,row,row,eq]
  abel

theorem field_tangent {p : Poly} {R z : ℝ → ℝ → ℝ} {ι : ℝ}
    (h : IrrationalTorus p R z ι) (L : ℝ) (y : Plane) :
    ∃ u, fderiv ℝ (torusMap R z) y u = (L • target p) (torusMap R z y) := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,dk⟩ := h
  obtain ⟨a,pa,e,_⟩ := dk y
  refine ⟨(L/a) • (ι,1),?_⟩
  rw [map_smul,e,smul_smul,div_mul_cancel₀ _ pa.ne']
  rfl

end PlasmaLean.Circular.Construction.Flow.Stress
