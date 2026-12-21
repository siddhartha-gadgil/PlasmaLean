/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularStackSymmetry

/-! # The symmetric shape kernel represents the cokernel at index zero -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.CoilControl
open Set Filter Topology Fields MeasureTheory Real
open scoped ContDiff Interval

theorem kernel_representation {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] {L : X →L[ℝ] Y}
    (fred : L.IsFredholm)
    (idx : Module.finrank ℝ L.ker = Module.finrank ℝ (Y ⧸ L.range))
    (B : X →ₗ[ℝ] Y →ₗ[ℝ] ℝ)
    (symm : ∀ x g, B x (L g) = B g (L x)) (inj : Function.Injective B)
    (ℓ : Y →L[ℝ] ℝ) (van : ∀ y ∈ L.range, ℓ y = 0) :
    ∃ g, ∀ y, ℓ y = B g y := by
  let : FiniteDimensional ℝ L.ker := fred.finite_ker
  let := finite_quotient fred
  have desc (g : L.ker) : L.range ≤ (B g).ker := by
    rintro _ ⟨x,rfl⟩
    change B g (L x) = 0
    rw [symm,show L g = 0 from g.property,map_zero]
  let A : L.ker →ₗ[ℝ] Module.Dual ℝ (Y ⧸ L.range) :=
    { toFun := fun g => L.range.liftQ (B g) (desc g)
      map_add' := by
        intro g k
        apply LinearMap.ext
        intro y
        obtain ⟨z,rfl⟩ := Submodule.Quotient.mk_surjective _ y
        simp
      map_smul' := by
        intro a g
        apply LinearMap.ext
        intro y
        obtain ⟨z,rfl⟩ := Submodule.Quotient.mk_surjective _ y
        simp }
  have ai : Function.Injective A := by
    intro g k e
    refine Subtype.ext (inj (LinearMap.ext fun y => ?_))
    exact DFunLike.congr_fun e (Submodule.Quotient.mk y)
  have sur := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (idx.trans Subspace.dual_finrank_eq.symm) (f := A)).mp ai
  obtain ⟨g,hg⟩ := sur (L.range.liftQ ℓ.toLinearMap (fun y hy => van y hy))
  exact ⟨g,fun y => (DFunLike.congr_fun hg (Submodule.Quotient.mk y)).symm⟩

end PlasmaLean.Circular.CoilControl
