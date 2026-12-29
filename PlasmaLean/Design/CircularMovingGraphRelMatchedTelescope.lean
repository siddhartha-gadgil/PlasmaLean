/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelMatchedGauss

/-! # The weak curl on three smooth regions -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
open Fields MeasureTheory Set Filter Topology Metric
open Bath.Burn Bath.Burn.Rel
open scoped NNReal ENNReal ContDiff RealInnerProductSpace

open Layer
namespace Matched

open PhaseData CoilControl CoilControl.SmoothBoundary CurvedFace Dilute.FirstFlux
open Fields.QSRank Vacuum RelBackground
namespace Mollifier
variable {I O : Set Space} {x : Space} {r R M : ℝ}
  {Y V : Space → Space} {μ : Measure Space}
open scoped Classical
variable {A B C : Space → Space} {ψ : Space → ℝ}

structure Parts (I O : Set Space) (Y A B C : Space → Space) : Prop where
  inner : IsOpen I
  outer : IsOpen O
  sub : I ⊆ O
  a : ContDiff ℝ 1 A
  b : ContDiff ℝ 1 B
  c : ContDiff ℝ 1 C
  curl : ∀ᵐ x, fieldCurl Y x = 0
  near : ∀ᵐ x, ∃ Z, Y =ᶠ[𝓝 x] Z ∧
    (if x ∈ I then Z = A else if x ∈ O then Z = B else Z = C)

def test (e : Space) (ψ : Space → ℝ) (A : Space → Space) (x : Space) :=
  ψ x • cross e (A x)

theorem test_smooth (h : ContDiff ℝ 1 A) (p : ContDiff ℝ 1 ψ) (e : Space) :
    ContDiff ℝ 1 (test e ψ A) :=
  p.smul ((crossBilinear e).contDiff.comp h)

theorem test_compact (k : HasCompactSupport ψ) (e : Space) (A : Space → Space) :
    HasCompactSupport (test e ψ A) :=
  k.smul_right

theorem test_div (x : Space) (e : Space) (h : ContDiff ℝ 1 A) (p : ContDiff ℝ 1 ψ)
    (m : Y =ᶠ[𝓝 x] A) (i : fieldCurl Y x = 0) :
    fderiv ℝ ψ x (cross e (Y x)) = fieldDiv (test e ψ A) x := by
  have f := h.differentiable one_ne_zero x
  have g : DifferentiableAt ℝ (fun y => cross e (A y)) x :=
    (crossBilinear e).differentiableAt.comp x f
  rw [fieldCurl,m.fderiv_eq] at i
  change fieldCurl A x = 0 at i
  unfold test
  rw [fieldDiv_smul (p.differentiable one_ne_zero x) g,div_cross_const _ x f e,
    i,inner_zero_right,neg_zero,mul_zero,add_zero,m.self_of_nhds]
  rfl

theorem Parts.telescope (h : Parts I O Y A B C) (p : ContDiff ℝ 1 ψ)
    (k : HasCompactSupport ψ) (e : Space) :
    ∫ x, fderiv ℝ ψ x (cross e (Y x)) =
      (∫ x in I, fieldDiv (test e ψ A - test e ψ B) x) +
      (∫ x in O, fieldDiv (test e ψ B - test e ψ C) x) := by
  let Z := test e ψ
  have t {f g : Space → Space} (a : ContDiff ℝ 1 f) (b : ContDiff ℝ 1 g) (x : Space) :
      fieldDiv (Z f - Z g) x = fieldDiv (Z f) x - fieldDiv (Z g) x := by
    rw [fieldDiv,fieldDiv,fieldDiv,fderiv_sub ((test_smooth a p e).differentiable one_ne_zero x)
      ((test_smooth b p e).differentiable one_ne_zero x),divOp_sub]
  have i {f : Space → Space} (a : ContDiff ℝ 1 f) (b : HasCompactSupport f) :
      Integrable (fieldDiv f) :=
    integrable_fieldDiv a b.isCompact (fun _ m => image_eq_zero_of_notMem_tsupport m)
  have j := i (test_smooth h.c p e) (test_compact k e C)
  have l := (i ((test_smooth h.a p e).sub (test_smooth h.b p e))
    ((test_compact k e A).sub (test_compact k e B))).indicator h.inner.measurableSet
  have r := (i ((test_smooth h.b p e).sub (test_smooth h.c p e))
    ((test_compact k e B).sub (test_compact k e C))).indicator h.outer.measurableSet
  have a : (fun x => fderiv ℝ ψ x (cross e (Y x))) =ᵐ[volume]
      I.indicator (fieldDiv (Z A-Z B)) + O.indicator (fieldDiv (Z B-Z C)) + fieldDiv (Z C) := by
    filter_upwards [h.near,h.curl] with x hx u
    obtain ⟨G,d,b⟩ := hx
    simp only [Pi.add_apply]
    by_cases xI : x ∈ I
    · rw [ite_eq_left xI] at b
      subst G
      rw [indicator_of_mem xI,indicator_of_mem (h.sub xI),t h.a h.b,t h.b h.c,
        test_div x e h.a p d u]
      change fieldDiv (Z A) x = _
      ring
    rw [ite_eq_right xI] at b
    rw [indicator_of_notMem xI,zero_add]
    by_cases xO : x ∈ O
    · rw [ite_eq_left xO] at b
      subst G
      rw [indicator_of_mem xO,t h.b h.c,sub_add_cancel,test_div x e h.b p d u]
    rw [ite_eq_right xO] at b
    subst G
    rw [indicator_of_notMem xO,zero_add,test_div x e h.c p d u]
  rw [integral_congr_ae a]
  erw [integral_add' (l.add r) j,integral_add' l r,
    integral_fieldDiv_eq_zero (test_smooth h.c p e) (test_compact k e C),
    add_zero,integral_indicator h.inner.measurableSet,integral_indicator h.outer.measurableSet]
  rfl

end Mollifier

end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
