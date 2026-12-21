/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularFrameSolve
public import PlasmaLean.Design.CircularStripBounds

/-! # Periodic data at the unperturbed circle -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.CircleEquation
open Real Set

/-- Angular translation preserves the full derivative of the periodic perturbation. -/
theorem periodic_derivative {E : Plane → Plane}
    (h : ∀ x : Plane, E (x.1+2*π,x.2) = E x) (x : Plane) :
    fderiv ℝ E (x.1+2*π,x.2) = fderiv ℝ E x := by
  have eq : (fun z : Plane => E (z + (2*π,0))) = E := by
    funext z
    rw [show z + (2*π,0) = (z.1+2*π,z.2) by ext <;> simp]
    exact h z
  rw [show (x.1+2*π,x.2) = x + (2*π,0) by ext <;> simp,← fderiv_comp_add_right,eq]

/-- At the reference launch the two forcings are exactly the components
of the perturbation. The shear uses its vertical derivative. -/
theorem base_data {τ s r ε : ℝ} {E : Plane → Plane}
    (sm : SmallError 10 ε 1 5 E) (hr : r ∈ Icc 2 4) (hs : s ≠ 0) :
    let X := fun t => ((t,r):Plane)
    let W := fun _ : ℝ => ((1,0):Plane)
    let Ω := shift τ s r
    let g := fun _ : ℝ => (1:ℝ)
    let B := normalRhs τ s Ω 0 E X W g
    let D := angleRhs τ s Ω 0 E X W
    let C := shear τ Ω E X W g
    (ContDiff ℝ 6 B ∧ Function.Periodic B (2*π)) ∧
    (ContDiff ℝ 6 D ∧ Function.Periodic D (2*π)) ∧
    (ContDiff ℝ 6 C ∧ Function.Periodic C (2*π)) := by
  intro X W Ω g B D C
  have hy : r ∈ Icc (1:ℝ) 5 := by constructor <;> linarith [hr.1,hr.2]
  have c (t : ℝ) := (sm.global (X t) hy).1
  have cx : ContDiff ℝ 6 X := by unfold X; fun_prop
  have ce : ContDiff ℝ 6 (fun t => E (X t)) :=
    contDiff_iff_contDiffAt.mpr (fun t => ((c t).of_le (by norm_num : (6:WithTop ℕ∞) ≤ ↑(10:ℕ))).comp
      t cx.contDiffAt)
  have cf : ContDiff ℝ 6 (fun t => fderiv ℝ E (X t)) := by
    apply contDiff_iff_contDiffAt.mpr
    intro t
    exact ((c t).fderiv_right (by norm_num : (6:WithTop ℕ∞)+1 ≤ ↑(10:ℕ))).comp t cx.contDiffAt
  have b : B = fun t => (E (X t)).2 := by
    funext t
    simp [B,normalRhs,defect,W,g,slope,twistStep,X]
    field_simp
  have d : D = fun t => (E (X t)).1 := by
    funext t
    simp [D,angleRhs,defect,W,twistStep,Ω,shift,X]
    field_simp
    ring
  have k : C = fun t => τ + (fderiv ℝ E (X t) up).1 := by
    funext t
    simp [C,shear,twistColumn,g,W]
  rw [b,d,k]
  refine ⟨⟨ce.snd,fun t => congrArg Prod.snd (sm.1 (X t))⟩,
    ⟨ce.fst,fun t => congrArg Prod.fst (sm.1 (X t))⟩,
    contDiff_const.add (cf.clm_apply contDiff_const).fst,?_⟩
  intro t
  exact congrArg (fun L : Plane →L[ℝ] Plane => τ + (L up).1) (periodic_derivative sm.1 (X t))

end PlasmaLean.Circular.Construction.Flow.CircleEquation
