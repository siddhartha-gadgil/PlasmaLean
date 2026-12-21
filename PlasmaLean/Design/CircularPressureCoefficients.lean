/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularSolveTrace

/-! # Four successive signed equations for a fixed interior field -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow
open PolynomialField Vacuum Design.RationalStellarator Real Rotation
open Set Harmonic Axis Filter MeasureTheory Control
open scoped Topology

variable {p : Poly}

open Fields Forms Contract
open scoped RealInnerProductSpace


variable {R z : ℝ → ℝ → ℝ} {ι : ℝ}

theorem IrrationalTorus.pressure_coefficients (h : IrrationalTorus p R z ι) :
    let K := torusMap R z
    ∃ (X Y Z W : ℝ × ℝ → Space) (a b c d : ℝ),
      TraceForm K X 13 a ∧ TraceForm K Y 9 b ∧ TraceForm K Z 5 c ∧ TraceForm K W 1 d ∧
      ∀ q, let B := target p (K q)
           ⟪X q,B⟫ = 1 ∧ ⟪Y q,B⟫ = -‖X q‖^2 / 2 ∧ ⟪Z q,B⟫ = -⟪X q,Y q⟫ ∧
           ⟪W q,B⟫ = -⟪X q,Z q⟫ - ‖Y q‖^2 / 2 := by
  intro K
  obtain ⟨X,a,hx,dx⟩ := h.solve_trace 13 (by norm_num) (g := fun _ => 1)
    contDiff_const (fun _ _ => rfl) (fun _ _ => rfl)
  obtain ⟨Y,b,hy,dy⟩ := h.solve_trace 9 (by norm_num) (g := fun q => -‖X q‖^2 / 2)
    ((hx.1.norm_sq (𝕜 := ℝ)).neg.div_const _) (fun x t => by rw [hx.2.1]) (fun x t => by rw [hx.2.2.1])
  obtain ⟨Z,c,hz,dz⟩ := h.solve_trace 5 (by norm_num) (g := fun q => -⟪X q,Y q⟫)
    (((hx.of_le (show 9 ≤ 13 by norm_num)).1.inner ℝ hy.1).neg)
    (fun x t => by rw [hx.2.1,hy.2.1]) (fun x t => by rw [hx.2.2.1,hy.2.2.1])
  have cx := (hx.of_le (show 5 ≤ 13 by norm_num)).1
  have cy := (hy.of_le (show 5 ≤ 9 by norm_num)).1
  obtain ⟨W,d,hw,dw⟩ := h.solve_trace 1 (by norm_num)
    (g := fun q => -⟪X q,Z q⟫ - ‖Y q‖^2 / 2)
    ((cx.inner ℝ hz.1).neg.sub ((cy.norm_sq (𝕜 := ℝ)).div_const _))
    (fun x t => by rw [hx.2.1,hy.2.1,hz.2.1])
    (fun x t => by rw [hx.2.2.1,hy.2.2.1,hz.2.2.1])
  exact ⟨X,Y,Z,W,a,b,c,d,hx,hy,hz,hw,fun q => ⟨dx q,dy q,dz q,dw q⟩⟩

end PlasmaLean.Circular.Construction.Flow
