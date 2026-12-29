/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphWallL2Nearby
public import PlasmaLean.Design.CircularMovingFaceMiddle

/-! # Second fundamental forms for fields specified only on the face -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow
open Set Filter Topology Fields MeasureTheory Real
open scoped Interval
open PolynomialField Vacuum Design.RationalStellarator Real Rotation
open Harmonic Axis Control Forms Contract CircleEquation
open PlasmaLean.Circular.CoilControl.Newton

open PhaseData Stress Metric Persist

namespace Persist.GraphMetric.WallL2

open CoilControl SmoothBoundary Frequency CurvedFace Fields.QSRank
open scoped Classical ComplexConjugate RealInnerProductSpace ContDiff ENNReal

variable {i o : CurvedFace} {X Y Z : Space → Space}
    {A B K N : Map3} {δ ε l m n : ℝ} {Ψ : Space ≃ₜ Space} {W : Set Space}

/-- The two surface components of a tangent vector in a regular chart.
The formula ignores any additional component normal to the chart. -/
def surfaceComponents (K A : Map3) (q : Plane) : Plane :=
  (⟪surfaceGrad K Prod.fst q,A q⟫,⟪surfaceGrad K Prod.snd q,A q⟫)

theorem components_eq {q : Plane} (imm : Function.Injective (fderiv ℝ K q))
    {v : Plane} (e : fderiv ℝ K q v = A q) : surfaceComponents K A q = v := by
  rw [surfaceComponents,← e,(surfaceGrad_spec imm).2,(surfaceGrad_spec imm).2,
    hasFDerivAt_fst.fderiv,hasFDerivAt_snd.fderiv]
  rfl

/-- The outward second fundamental form evaluated on a tangent trace.
The normal supplied to this formula is the inward chart normal. -/
def secondForm (K N A : Map3) (q : Plane) : ℝ :=
  -⟪fderiv ℝ N q (surfaceComponents K A q),A q⟫

/-- Evaluate the difference of the two curvatures with physical area. -/
def curvatureCost (K N A B : Map3) (q : Plane) : ℝ :=
  faceJac K q * (secondForm K N A q - secondForm K N B q)

theorem secondForm_continuous (ck : ContDiff ℝ 2 K) (cn : ContDiff ℝ 1 N)
    (imm : ∀ q, Function.Injective (fderiv ℝ K q)) (a : ContDiff ℝ 1 A) :
    Continuous (secondForm K N A) := by
  have s {F : Label} (h : ContDiff ℝ 2 F) :
      Continuous (fun q => ⟪surfaceGrad K F q,A q⟫) :=
    ((surfaceGrad_order 1 ck h imm).inner ℝ a).continuous
  have r : Continuous (surfaceComponents K A) := (s contDiff_fst).prodMk (s contDiff_snd)
  exact (((cn.continuous_fderiv one_ne_zero).clm_apply r).inner a.continuous).neg

theorem curvature_continuous (ck : ContDiff ℝ 2 K) (cn : ContDiff ℝ 1 N)
    (imm : ∀ q, Function.Injective (fderiv ℝ K q)) (a : ContDiff ℝ 1 A)
    (b : ContDiff ℝ 1 B) : Continuous (curvatureCost K N A B) :=
  (areaJet_continuous.comp (ck.continuous_fderiv (by norm_num))).mul
    ((secondForm_continuous ck cn imm a).sub (secondForm_continuous ck cn imm b))

/-- Differentiating tangency does not require an extension of the field. -/
theorem secondForm_eq {q v : Plane}
    (imm : Function.Injective (fderiv ℝ K q)) (cn : ContDiff ℝ 1 N)
    (ca : ContDiff ℝ 1 A) (t : ∀ z, ⟪A z,N z⟫ = 0)
    (e : fderiv ℝ K q v = A q) :
    secondForm K N A q = ⟪fderiv ℝ A q v,N q⟫ := by
  have z := fderiv_inner_apply ℝ (cn.differentiable one_ne_zero q)
    (ca.differentiable one_ne_zero q) v
  have h : (fun z => ⟪N z,A z⟫) = fun _ => (0:ℝ) :=
    funext fun z => (real_inner_comm _ _).trans (t z)
  rw [h,real_inner_comm _ (N q)] at z
  simp only [fderiv_fun_const] at z
  rw [secondForm,components_eq imm e]
  exact (eq_neg_of_add_eq_zero_left z.symm).symm

theorem perp (i : CurvedFace) (c : ContDiff ℝ 2 Ψ)
    (iv : ∀ x, (fderiv ℝ Ψ x).IsInvertible) (q v : Plane) :
    ⟪fderiv ℝ (movedPoint Ψ i) q v,movedNormal Ψ i q⟫ = 0 := by
  rw [moved_d i c,ContinuousLinearMap.comp_apply,movedNormal,real_inner_smul_right,
    conormal,ContinuousLinearMap.adjoint_inner_right,(iv _).inverse_apply_self,i.normal,mul_zero]

end Persist.GraphMetric.WallL2
end PlasmaLean.Circular.Construction.Flow
