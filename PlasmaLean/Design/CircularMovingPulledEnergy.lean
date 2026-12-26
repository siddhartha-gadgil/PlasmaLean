/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingMetricOperator

/-! # Transport of finite-energy classical potentials to the fixed gradient space -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist
open Set Fields Real Axis
open PolynomialField Vacuum Design.RationalStellarator Rotation
open Harmonic Control Forms Contract
open PlasmaLean.Circular.CoilControl.Newton

open Filter Topology Metric
open scoped ContDiff

open MeasureTheory
open scoped RealInnerProductSpace

open CoilControl.SmoothBoundary

variable {U D : Set Space} {φ : Space → ℝ}

/-- Compactly supported test gradients as elements of the closed energy space. -/
def testGradient (U : Set Space) (c : ContDiff ℝ 2 φ) (k : HasCompactSupport φ) :
    gradientSpace U :=
  ⟨(test_gradient_mem U c k).toLp _, (Submodule.le_topologicalClosure _)
    (Submodule.subset_span ⟨φ,c,k,rfl⟩)⟩

theorem testGradient_ae (U : Set Space) (c : ContDiff ℝ 2 φ) (k : HasCompactSupport φ) :
    ⇑(testGradient U c k).val =ᵐ[volume.restrict U] gradient φ :=
  (test_gradient_mem U c k).coeFn_toLp

/-- Finite energy and decay suffice to approximate a C¹ gradient by test gradients. -/
theorem decaying_gradient_mem (c : ContDiff ℝ 1 φ)
    (d : Tendsto φ (cocompact Space) (𝓝 0)) (m : MemLp (gradient φ) 2 (volume.restrict U)) :
    m.toLp _ ∈ gradientSpace U := by
  unfold gradientSpace
  rw [← Submodule.orthogonal_orthogonal_eq_closure]
  intro z hz
  have test (v : Space → ℝ) (cv : ContDiff ℝ 2 v) (kv : HasCompactSupport v) :
      (∫ x in U, fderiv ℝ v x (z x)) = 0 := by
    have h := (Submodule.mem_orthogonal' _ _).mp hz _
      (Submodule.subset_span (show (test_gradient_mem U cv kv).toLp (gradient v) ∈
        testGradients U from ⟨v,cv,kv,rfl⟩))
    rw [shell_inner] at h
    refine Eq.trans (integral_congr_ae ?_) h
    filter_upwards with x
    rw [real_inner_comm,inner_gradient_left]
  have eq : (fun x => ⟪z x,(m.toLp _) x⟫) =ᵐ[volume.restrict U]
      fun x => fderiv ℝ φ x (z x) := by
    filter_upwards [m.coeFn_toLp] with x hx
    rw [hx,real_inner_comm,inner_gradient_left]
  rw [L2.inner_def,integral_congr_ae eq]
  exact decaying_test c d test ((L2.integrable_inner z (m.toLp _)).congr eq)

namespace AmbientShift

variable (P : AmbientShift) (t : ℝ) (mu : MeasurableSet U) (sub : U ⊆ D)
    (a : HarmonicSide D) (ma : MemLp a.Y 2 (volume.restrict U))

/-- The pullback agrees with the original function away from a compact set. -/
theorem pull_decay {u : Space → ℝ} (d : Tendsto u (cocompact Space) (𝓝 0)) :
    Tendsto (u ∘ P.move t) (cocompact Space) (𝓝 0) := by
  obtain ⟨L,cp,fix⟩ := P.compact
  apply d.congr'
  filter_upwards [cp.compl_mem_cocompact] with x hx
  simp only [Function.comp_apply,fix t x hx]

/-- A compactly supported change of coordinates preserves finite energy, even
without imposing invariance of the integration region. -/
theorem pull_mem {u : Space → ℝ} (c : ContDiff ℝ 1 u)
    (m : MemLp (gradient u) 2 (volume.restrict U)) :
    MemLp (gradient (u ∘ P.move t)) 2 (volume.restrict U) := by
  obtain ⟨L,cp,fix⟩ := P.compact
  let g := gradient (u ∘ P.move t) - gradient u
  have cg : Continuous g := by
    have h {f : Space → ℝ} (cf : ContDiff ℝ 1 f) : Continuous (gradient f) :=
      (InnerProductSpace.toDual ℝ Space).symm.continuous.comp (cf.continuous_fderiv one_ne_zero)
    exact (h (c.comp ((P.regular t).of_le (by simp)))).sub (h c)
  have kg : HasCompactSupport g := by
    apply HasCompactSupport.of_support_subset_isCompact cp
    intro x hx
    by_contra bad
    have e : u ∘ P.move t =ᶠ[𝓝 x] u := by
      filter_upwards [cp.isClosed.isOpen_compl.mem_nhds bad] with y hy
      simp only [Function.comp_apply,fix t y hy]
    exact hx (by simp [g,_root_.gradient,e.fderiv_eq])
  have mg : MemLp g 2 (volume.restrict U) := cg.memLp_of_hasCompactSupport kg
  simpa only [g,sub_add_cancel] using mg.add m

private theorem grad_eq (sub : U ⊆ D) (a : HarmonicSide D) (x : Space) (hx : x ∈ U) :
    gradient a.u x = a.Y x :=
  ext_inner_right ℝ fun v => inner_gradient_left.trans (a.grad x (sub hx) v)

include mu sub ma in
theorem pull_harmonic_mem : MemLp (gradient (a.u ∘ P.move t)) 2 (volume.restrict U) := by
  apply P.pull_mem t a.cu
  apply MemLp.ae_eq _ ma
  filter_upwards [ae_restrict_mem mu] with x hx
  exact (grad_eq sub a x hx).symm

/-- The pulled solution, represented by its gradient in the fixed energy space. -/
def pulledEnergy (mu : MeasurableSet U) (sub : U ⊆ D) (a : HarmonicSide D)
    (ma : MemLp a.Y 2 (volume.restrict U)) : gradientSpace U :=
  ⟨(P.pull_harmonic_mem t mu sub a ma).toLp _,
    decaying_gradient_mem (a.cu.comp ((P.regular t).of_le (by simp)))
      (P.pull_decay t a.decay) _⟩

theorem pulledEnergy_ae :
    ⇑(P.pulledEnergy t mu sub a ma).val =ᵐ[volume.restrict U] gradient (a.u ∘ P.move t) :=
  (P.pull_harmonic_mem t mu sub a ma).coeFn_toLp

/-- Physical energy equals the pulled-back metric pairing of the gradients. -/
theorem pulledEnergy_pair (mu : MeasurableSet U) (inv : P.move t '' U = U) (sub : U ⊆ D)
    (a : HarmonicSide D) (ma : MemLp a.Y 2 (volume.restrict U))
    (b : HarmonicSide D) (mb : MemLp b.Y 2 (volume.restrict U)) :
    ⟪P.metricOperator U t (P.pulledEnergy t mu sub a ma),P.pulledEnergy t mu sub b mb⟫ =
      ∫ x in U, ⟪a.Y x,b.Y x⟫ := by
  rw [P.metricOperator_pair]
  refine Eq.trans ?_ ((P.dirichlet_change t mu inv a.cu b.cu).symm.trans ?_)
  · apply integral_congr_ae
    filter_upwards [P.pulledEnergy_ae t mu sub a ma,P.pulledEnergy_ae t mu sub b mb] with x hx hy
    rw [hx,hy]
  · apply setIntegral_congr_fun mu
    intro x hx
    simp only [grad_eq sub a x hx,grad_eq sub b x hx]

/-- Compact test functions remain admissible after the inverse coordinate change. -/
theorem inverse_test (c : ContDiff ℝ 2 φ) (k : HasCompactSupport φ) :
    ContDiff ℝ 2 (φ ∘ P.move (-t)) ∧ HasCompactSupport (φ ∘ P.move (-t)) :=
  ⟨c.comp ((P.regular _).of_le (by simp)),k.comp_homeomorph (P.homeomorph (-t))⟩

/-- Testing the pulled-back solution is equivalent to testing the physical field
against the transported potential. -/
theorem pulledEnergy_test (mu : MeasurableSet U) (inv : P.move t '' U = U) (sub : U ⊆ D)
    (a : HarmonicSide D) (ma : MemLp a.Y 2 (volume.restrict U))
    (c : ContDiff ℝ 2 φ) (k : HasCompactSupport φ) :
    ⟪P.metricOperator U t (P.pulledEnergy t mu sub a ma),testGradient U c k⟫ =
      ∫ x in U, ⟪a.Y x,gradient (φ ∘ P.move (-t)) x⟫ := by
  have cv := (P.inverse_test t c k).1.of_le (by norm_num : (1:WithTop ℕ∞) ≤ 2)
  have h := P.dirichlet_change t mu inv a.cu cv
  rw [show (φ ∘ P.move (-t)) ∘ P.move t = φ from funext fun x => congrArg φ (P.inverse t x)] at h
  rw [P.metricOperator_pair]
  refine Eq.trans ?_ (h.symm.trans ?_)
  · apply integral_congr_ae
    filter_upwards [P.pulledEnergy_ae t mu sub a ma,testGradient_ae U c k] with x hx hy
    rw [hx,hy]
  · apply setIntegral_congr_fun mu
    intro x hx
    simp only [grad_eq sub a x hx]

end AmbientShift
end PlasmaLean.Circular.Construction.Flow.Persist
