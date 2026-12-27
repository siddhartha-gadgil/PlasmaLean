/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularRigidConstruction

/-! # A local analytic solution of the parameterized Picard equation -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Picard
open Filter Topology

theorem implicit_step {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {S : E → E} {x : E} (h : AnalyticAt ℝ S x) :
    ∃ g : ℝ × E → E, AnalyticAt ℝ g (0,x) ∧ g (0,x) = x ∧
      ∀ᶠ y in 𝓝 ((0:ℝ),x), g y = y.2 + y.1 • S (g y) := by
  let F : ℝ × E → ℝ × E := fun y => (y.1,y.2 - y.1 • S y.2)
  let p := ContinuousLinearMap.fst ℝ ℝ E
  let q := ContinuousLinearMap.snd ℝ ℝ E
  let L := p.prod (q - p.smulRight (S x))
  let M := p.prod (q + p.smulRight (S x))
  have left : Function.LeftInverse M L := by
    intro y
    change (y.1,y.2-y.1 • S x+y.1 • S x) = y
    simp
  have right : Function.RightInverse M L := by
    intro y
    change (y.1,y.2+y.1 • S x-y.1 • S x) = y
    simp
  let i := ContinuousLinearEquiv.ofContinuousLinearMap L M
    (ContinuousLinearMap.ext right) (ContinuousLinearMap.ext left)
  have s : AnalyticAt ℝ (S ∘ Prod.snd) ((0:ℝ),x) := h.comp analyticAt_snd
  have a : AnalyticAt ℝ F (0,x) :=
    analyticAt_fst.prod (analyticAt_snd.sub (analyticAt_fst.smul s))
  have d : HasStrictFDerivAt F (i : (ℝ × E) →L[ℝ] (ℝ × E)) (0,x) := by
    have step := p.hasStrictFDerivAt.smul s.hasStrictFDerivAt
    rw [show p (0,x) = 0 from rfl, zero_smul,zero_add] at step
    exact p.hasStrictFDerivAt.prodMk (q.hasStrictFDerivAt.sub step)
  have fixed : F (0,x) = (0,x) := by simp [F]
  let e := d.toOpenPartialHomeomorph F
  have inv : AnalyticAt ℝ e.symm (F (0,x)) :=
    e.analyticAt_symm' (i := i) d.mem_toOpenPartialHomeomorph_source a d.hasFDerivAt.fderiv
  have eq : e.symm (F (0,x)) = (0,x) := d.localInverse_apply_image
  have near : ∀ᶠ y in 𝓝 (F (0,x)), F (e.symm y) = y := d.eventually_right_inverse
  rw [fixed] at inv eq near
  refine ⟨Prod.snd ∘ e.symm,analyticAt_snd.comp inv,congrArg Prod.snd eq,?_⟩
  filter_upwards [near] with y hy
  have ht : (e.symm y).1 = y.1 := by exact (congrArg Prod.fst hy : (F (e.symm y)).1 = y.1)
  have hu : (e.symm y).2 - (e.symm y).1 • S (e.symm y).2 = y.2 := congrArg Prod.snd hy
  rw [ht] at hu
  exact sub_eq_iff_eq_add.mp hu

end PlasmaLean.Circular.Construction.Flow.Picard
