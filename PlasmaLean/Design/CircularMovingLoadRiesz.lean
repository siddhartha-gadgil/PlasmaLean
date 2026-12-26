/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingWeakCrossUniform
public import PlasmaLean.Design.CircularMovingEnergyGradient

/-! # Representing bounded loads on the gradient space -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow

open Set Fields Real
open PolynomialField Vacuum Design.RationalStellarator Rotation
open Harmonic Axis Control Forms Contract CircleEquation
open PlasmaLean.Circular.CoilControl.Newton

namespace Persist

open MeasureTheory

open Filter

open Topology Metric

open CurvedFace

open CoilControl.SmoothBoundary

open scoped ContDiff


open Frequency CoilControl PhaseData


open scoped RealInnerProductSpace

/-- Compactly supported potentials for testing a weak Neumann equation. -/
def potentials : Submodule ℝ (Space → ℝ) where
  carrier := {u | ContDiff ℝ 2 u ∧ HasCompactSupport u}
  zero_mem' := ⟨contDiff_const,by simp [HasCompactSupport]⟩
  add_mem' := fun a b => ⟨a.1.add b.1,a.2.add b.2⟩
  smul_mem' := fun c u a =>
    ⟨contDiff_const.smul a.1,show HasCompactSupport ((fun _ : Space => c) • u) from a.2.smul_left⟩

theorem test_regularity (u : potentials) : ContDiff ℝ 2 u.val ∧ HasCompactSupport u.val :=
  u.property

/-- Restricted gradient, as an element of the completed space. -/
def testVector (D : Set Space) (u : potentials) : gradientSpace D :=
  ⟨(test_gradient_mem D (test_regularity u).1 (test_regularity u).2).toLp (gradient u.val),
    (Submodule.le_topologicalClosure _)
      (Submodule.subset_span ⟨u.val,(test_regularity u).1,(test_regularity u).2,rfl⟩)⟩

theorem testVector_ae (D : Set Space) (u : potentials) :
    (testVector D u).val =ᵐ[volume.restrict D] gradient u.val :=
  (test_gradient_mem D (test_regularity u).1 (test_regularity u).2).coeFn_toLp

theorem potential_add (u v : potentials) :
    gradient (u+v).val = gradient u.val + gradient v.val := by
  funext x
  change gradient (u.val+v.val) x = _
  unfold _root_.gradient
  rw [fderiv_add ((test_regularity u).1.differentiable (by norm_num) x)
    ((test_regularity v).1.differentiable (by norm_num) x),map_add]
  rfl

theorem potential_smul (c : ℝ) (u : potentials) :
    gradient (c • u).val = c • gradient u.val := by
  funext x
  change gradient (c • u.val) x = _
  unfold _root_.gradient
  rw [fderiv_const_smul ((test_regularity u).1.differentiable (by norm_num) x),map_smul]
  rfl

/-- The compactly supported tests act linearly even when restriction has kernel. -/
def testMap (D : Set Space) : potentials →ₗ[ℝ] gradientSpace D where
  toFun := testVector D
  map_add' u v := by
    apply Subtype.ext
    apply Lp.ext
    filter_upwards [testVector_ae D (u+v),Lp.coeFn_add (testVector D u).val (testVector D v).val,
      testVector_ae D u,testVector_ae D v] with x e a b c
    rw [e,potential_add]
    exact (a.trans (congrArg₂ (· + ·) b c)).symm
  map_smul' c u := by
    apply Subtype.ext
    apply Lp.ext
    filter_upwards [testVector_ae D (c • u),Lp.coeFn_smul c (testVector D u).val,
      testVector_ae D u] with x e a b
    rw [e,potential_smul]
    exact (a.trans (congrArg (c • ·) b)).symm

theorem testMap_dense (D : Set Space) : DenseRange (testMap D) := by
  intro x
  rw [IsInducing.subtypeVal.closure_eq_preimage_closure_image]
  let L := (gradientSpace D).subtype.comp (testMap D)
  have incl : Submodule.span ℝ (testGradients D) ≤ L.range := by
    apply Submodule.span_le.mpr
    rintro _ ⟨u,c,k,rfl⟩
    exact ⟨⟨u,c,k⟩,rfl⟩
  rw [← Set.range_comp]
  exact (closure_mono (show (Submodule.span ℝ (testGradients D) : Set (ShellL2 D)) ⊆
    range L from incl)) x.property

theorem testMap_sq (D : Set Space) (u : potentials) :
    ‖testMap D u‖^2 = ∫ x in D, ‖gradient u.val x‖^2 := by
  change ‖(testVector D u).val‖^2 = _
  rw [← real_inner_self_eq_norm_sq,L2.inner_def]
  apply integral_congr_ae
  filter_upwards [testVector_ae D u] with x h
  rw [h,real_inner_self_eq_norm_sq]

theorem test_riesz {X H : Type*} [AddCommGroup X] [Module ℝ X] [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] (J : X →ₗ[ℝ] H) (f : X →ₗ[ℝ] ℝ)
    {C : ℝ} (p : 0 ≤ C) (bd : ∀ u, ‖f u‖ ≤ C * ‖J u‖) :
    ∃ z : H, ‖z‖ ≤ C ∧ ∀ u, ⟪z,J u⟫ = f u := by
  choose g hg using J.surjective_rangeRestrict
  have e (x : J.range) : J (g x) = x.val := congrArg Subtype.val (hg x)
  have unique (x y : X) (eq : J x = J y) : f x = f y := by
    have z := bd (x - y)
    change ‖f (x - y)‖ ≤ C * ‖J (x - y)‖ at z
    rw [map_sub,map_sub,eq,sub_self,norm_zero,mul_zero] at z
    exact sub_eq_zero.mp (norm_le_zero_iff.mp z)
  let G : J.range →ₗ[ℝ] ℝ :=
    { toFun := fun x => f (g x)
      map_add' := fun x y => by
        rw [← map_add]
        apply unique
        rw [map_add,e,e,e]; rfl
      map_smul' := fun c x => by
        rw [RingHom.id_apply,← map_smul]
        apply unique
        rw [map_smul,e,e]; rfl }
  have b (x : J.range) : ‖G x‖ ≤ C * ‖x‖ := by
    have v : ‖f (g x)‖ ≤ C * ‖J (g x)‖ := bd _
    rw [e] at v
    exact v
  obtain ⟨a,ha,na⟩ := exists_extension_norm_eq J.range (G.mkContinuous C b)
  refine ⟨(InnerProductSpace.toDual ℝ H).symm a,?_,?_⟩
  · rw [LinearIsometryEquiv.norm_map,na]
    exact LinearMap.mkContinuous_norm_le _ p b
  · intro u
    let x := J.rangeRestrict u
    rw [InnerProductSpace.toDual_symm_apply]
    exact (ha x).trans (unique (g x) u (e x))

end Persist
end PlasmaLean.Circular.Construction.Flow
