/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphWallStrainMaps

/-! # Linear physical strain maps at a conducting wall -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow
open Set Filter Topology Fields MeasureTheory Real
open scoped Interval
open PolynomialField Vacuum Design.RationalStellarator Real Rotation
open Harmonic Axis Control Forms Contract CircleEquation
open PlasmaLean.Circular.CoilControl.Newton

namespace Persist.GraphMetric
open PhaseData Frequency CoilControl CoilControl.SmoothBoundary CurvedFace
open scoped RealInnerProductSpace ContDiff
open Fields.QSRank
namespace WallLinear
open WallClose

variable {i o : CurvedFace} {Ψ : Space ≃ₜ Space}
    {U V D K W : Set Space} {l μ p q b C : ℝ} {j : Jet K 0}
    {A B G F : Map3} {H : Space → Space}
    {v : TraceVacuum l j A B G F}
    (u : WallData v H μ p q b i o U V D W Ψ C)

def normForm {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (L : Motion i o Ψ →ₗ[ℝ] E) : QuadraticForm ℝ (Motion i o Ψ) :=
  LinearMap.BilinMap.toQuadraticMap ((innerₗ E).compl₁₂ L L)

theorem normForm_apply {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (L : Motion i o Ψ →ₗ[ℝ] E) (a : Motion i o Ψ) :
    normForm L a = ‖L a‖^2 := real_inner_self_eq_norm_sq _

def faceForm {J : Label} (c : Continuous J) (L : Motion i o Ψ →ₗ[ℝ] Label)
    (h : ∀ a, Continuous (L a)) : QuadraticForm ℝ (Motion i o Ψ) := by
  have it (a d) : Integrable (fun z => J z * L a z * L d z) cellMeasure :=
    cell_integrable ((c.mul (h a)).mul (h d))
  refine LinearMap.BilinMap.toQuadraticMap (LinearMap.mk₂ ℝ
    (fun a d => ∫ z, J z * L a z * L d z ∂cellMeasure) ?_ ?_ ?_ ?_)
  · intro a d r
    simp only [map_add,Pi.add_apply,mul_add,add_mul]
    exact integral_add (it a r) (it d r)
  · intro t a d
    rw [map_smul,smul_eq_mul,← integral_const_mul]
    apply integral_congr_ae
    filter_upwards with z
    simp only [Pi.smul_apply,smul_eq_mul]
    ring
  · intro a d r
    simp only [map_add,Pi.add_apply,mul_add]
    exact integral_add (it a d) (it a r)
  · intro t a d
    rw [map_smul,smul_eq_mul,← integral_const_mul]
    apply integral_congr_ae
    filter_upwards with z
    simp only [Pi.smul_apply,smul_eq_mul]
    ring

theorem faceForm_apply {J : Label} (c : Continuous J) (L : Motion i o Ψ →ₗ[ℝ] Label)
    (h : ∀ a, Continuous (L a)) (a : Motion i o Ψ) :
    faceForm c L h a = Load.potential J (L a) := by
  change (∫ z, J z * L a z * L a z ∂cellMeasure) = _
  simp only [Load.potential,mul_assoc,sq]

include u in
theorem jump_reg :
    Continuous (normalJump (torusMap v.R v.z) (movedNormal Ψ i) v.F v.G) ∧
    Continuous (normalJump (torusMap v.S v.w) (movedNormal Ψ o) v.G (H+v.correction.Y)) := by
  obtain ⟨Ω,vac,sub,_⟩ := u.pressure.2.2.1
  have ki : ContDiff ℝ 3 (torusMap v.R v.z) := by
    rw [← u.first]
    exact (u.reg.point_smooth i).of_le (by norm_num)
  have ko : ContDiff ℝ 3 (torusMap v.S v.w) := by
    rw [← u.last]
    exact (u.reg.point_smooth o).of_le (by norm_num)
  exact ⟨normalJump_continuous ki v.dom.inner.immersion (u.reg.normal_smooth i).continuous
    v.coreVac.isOpen v.shellVac.isOpen v.coreVac.contDiffOn v.shellVac.contDiffOn v.dom.inside,
    normalJump_continuous ko v.dom.outer.immersion (u.reg.normal_smooth o).continuous
    v.shellVac.isOpen vac.isOpen v.shellVac.contDiffOn
    ((vac.contDiffOn.of_le (by norm_num)).add v.correction.cy.contDiffOn)
    (fun _ m => ⟨(v.dom.outside m).1,sub (v.dom.outside m).2⟩)⟩

def height₁ : Motion i o Ψ →ₗ[ℝ] Label := ⟨⟨first,fun _ _ => rfl⟩,fun _ _ => rfl⟩
def height₂ : Motion i o Ψ →ₗ[ℝ] Label := ⟨⟨last,fun _ _ => rfl⟩,fun _ _ => rfl⟩

def action (γ : ℝ) : QuadraticForm ℝ (Motion i o Ψ) :=
  μ⁻¹ • (normForm (Q₁ i o Ψ v) + normForm (Q₂ i o Ψ v) + normForm (responseMap u) +
    faceForm (jump_reg u).1 height₁ (fun a => (labels a u.reg u.ref.oo).1.continuous) +
    faceForm (jump_reg u).2 height₂ (fun a => (labels a u.reg u.ref.oo).2.2.1.continuous)) +
  ((γ*p) • normForm (div₁ i o Ψ v) + (γ*q) • normForm (div₂ i o Ψ v))

theorem action_eq (γ : ℝ) (a : Motion i o Ψ) :
    action u γ a = wallQuadratic v H i o Ψ W (first a) (last a) (X a) (Y a)
      (responseMap u a) μ γ p q := by
  simp only [action,add_apply,smul_apply,smul_eq_mul,normForm_apply,
    mag_norm i o Ψ v u,div_norm,wallQuadratic]
  erw [faceForm_apply (jump_reg u).1 height₁,faceForm_apply (jump_reg u).2 height₂]
  rfl


theorem nonneg {γ : ℝ} (hg : 0 ≤ γ) (a : Motion i o Ψ) : 0 ≤ action u γ a := by
  rw [action_eq]
  exact ((u.stable _ _ _ _ (valid a)).2 _ (least u a) γ hg).1

theorem lower {γ : ℝ} (hg : 0 ≤ γ) (pm : 0 < μ) (a : Motion i o Ψ) :
    (2*μ)⁻¹ * (‖Q₁ i o Ψ v a‖^2 + ‖Q₂ i o Ψ v a‖^2 + ‖responseMap u a‖^2) +
      (γ*p*‖div₁ i o Ψ v a‖^2 + γ*q*‖div₂ i o Ψ v a‖^2) ≤ action u γ a := by
  rw [action_eq,mag_norm i o Ψ v u,div_norm]
  refine le_trans ?_ ((u.stable _ _ _ _ (valid a)).2 _ (least u a) γ hg).2.1
  apply add_le_add_left
  rw [mul_inv_rev, mul_assoc,div_eq_inv_mul]
  apply mul_le_mul_of_nonneg_left _ (inv_nonneg.mpr pm.le)
  exact (le_add_of_nonneg_right (weightedRow_nonneg i (first a))).trans
    (le_add_of_nonneg_right (weightedRow_nonneg o (last a)))

def completion (ρ σ : ℝ) {γ : ℝ} (hg : 0 ≤ γ) :
    ShiftCompletion (mass i o Ψ v ρ σ) (action u γ) 1 :=
  shift_completion _ _ _ (fun a => by rw [one_mul]; exact le_add_of_nonneg_left (nonneg u hg a))


end WallLinear
end Persist.GraphMetric
end PlasmaLean.Circular.Construction.Flow
