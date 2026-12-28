/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialConductionPlanarTubeCover

/-! # Jacobian and change of variables for the scaled tube -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
open Bath.Burn Bath.Burn.Rel Rel.Mild
open Fields MeasureTheory Set Filter Topology Metric Flight Flight.Species Real
open scoped RealInnerProductSpace Interval
namespace Conduction.PlanarResponse
open Planar.Line Rel.Average Rel.Collision

open Planar Planar.Kinetic
open scoped ContDiff
open Rel.Kernel Rel.Kernel.Local Rel.Kernel.Local.Reaction Column Column.Change
open Column.Change.Kato
namespace Opening

variable {T e M P D Z L : ℝ} {d : Calibrated} {par : Parameters}
    {angle : Fin 6 → ℝ → ℝ} {H : ℝ → Space} {l r₀ : Seed (charges e)}
    {h C R U : ℝ} {z : ℝ × ℝ} {v : ℝ} {i : Fin 6}

open Pulse Pulse.Discrepancy Pulse.Discrepancy.Rays Pulse.Discrepancy.Rays.Maxwell
open Column.Sheet CoilControl MaxwellGroup RelBackground
open Rel.Transfer (Sensors)
open Spatial

open Forms PolynomialField Vacuum Design.RationalStellarator Rotation
open scoped NNReal

variable {Ψ : Space ≃ₜ Space} {j : CurvedFace} {q : AnglePoint}

private theorem rect_det (D : BoxPoint →L[ℝ] Space) :
    (cartEquiv.symm.toContinuousLinearMap.comp D).det =
      ⟪D (1,0,0),cross (D (0,1,0)) (D (0,0,1))⟫ := by
  let A := D.comp cartEquiv.symm.toContinuousLinearMap
  have transfer : (cartEquiv.symm.toContinuousLinearMap.comp D).det = A.det := by
    change LinearMap.det _ = LinearMap.det _
    rw [← LinearMap.det_conj _ cartEquiv.toLinearEquiv]
    congr 1
    ext x : 1
    change cartEquiv (cartEquiv.symm (D (cartEquiv.symm x))) = _
    rw [cartEquiv.apply_symm_apply]
    rfl
  have triple : A.det = ⟪A (coordVec 0),cross (A (coordVec 1)) (A (coordVec 2))⟫ := by
    change LinearMap.det A.toLinearMap = _
    rw [← LinearMap.det_toMatrix (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis,Matrix.det_fin_three]
    simp [LinearMap.toMatrix_apply,coordVec,cross,crossProduct,PiLp.inner_apply,Fin.sum_univ_three]
    ring
  rw [transfer,triple]
  rfl

private theorem scale_both (L : ℝ) (a b : Space) :
    cross (L • a) (L • b) = L^2 • cross a b := by
  rw [← crossBilinear_apply,map_smul,map_smul,pow_two,mul_smul]
  rfl

def tubeJac (Ψ : Space ≃ₜ Space) (j : CurvedFace) :=
  boxJac cartEquiv (normalTube Ψ j 1)

namespace PhysicalFace
variable (a : PhysicalFace Ψ j)
include a

theorem jac_cont : Continuous (tubeJac Ψ j) := by
  have h := (a.smooth_tube 1).continuous_fderiv (by norm_num)
  exact (ContinuousLinearMap.continuous_det.comp
    ((continuous_const (y := cartEquiv.symm.toContinuousLinearMap)).clm_comp h)).abs

theorem jac_scaled {Λ : ℝ} (l : 0 < Λ) (p : BoxPoint) :
    boxJac cartEquiv (normalTube Ψ j Λ) p = Λ^2 * tubeJac Ψ j (p.1/Λ,p.2) := by
  let D := fderiv ℝ (normalTube Ψ j 1) (p.1/Λ,p.2)
  have t (v : Plane) : fderiv ℝ (normalTube Ψ j Λ) p (0,v) = Λ • D (0,v) := by
    unfold D
    rw [a.deriv_tube,a.deriv_tube,one_smul,smul_add,zero_smul,add_zero,add_zero,smul_smul,
      mul_div_cancel₀ _ l.ne']
  have u : fderiv ℝ (normalTube Ψ j Λ) p (1,0,0) = D (1,0,0) := by
    unfold D
    simp [a.deriv_tube,show ((0,0):Plane) = 0 from rfl]
  rw [boxJac,tubeJac,boxJac,rect_det,rect_det,u,t,t,scale_both,real_inner_smul_right,
    abs_mul,abs_of_nonneg (sq_nonneg Λ)]

theorem jac_base (q : Plane) : tubeJac Ψ j (0,q) = movedArea Ψ j q := by
  obtain ⟨_,_,_,m⟩ := a.shape
  obtain ⟨σ,o⟩ := oriented a.reg j m
  have e := o.2 q
  rw [← m] at e
  rw [tubeJac,boxJac,rect_det]
  simp only [a.deriv_tube,one_smul,zero_smul,zero_add,add_zero,
    show ((0,0):Plane) = 0 from rfl,map_zero,e]
  rw [outward,inner_neg_left,real_inner_smul_right,real_inner_self_eq_norm_sq,
    a.reg.normal_unit,one_pow,mul_one,abs_neg,abs_mul,o.1,one_mul,abs_of_pos (a.reg.area_pos j q)]

/-- Exact coarea formula for the whole physical collar including both
sides of the interface. The two angular seams have no duplication. -/
theorem coarea (p : 0 ≤ R) :
    ∀ᶠ Λ : ℝ in atTop, ∀ f : Space → ℝ,
      (∫ x in sheetBand Ψ j Λ R, f x) =
        Λ^2 * ∫ z in normalBox R,
          tubeJac Ψ j (z.1/Λ,z.2) * f (normalTube Ψ j Λ z) := by
  filter_upwards [a.normal_injective R,eventually_gt_atTop (0:ℝ)] with Λ inj pl f
  have ms : MeasurableSet (normalBox R) :=
    measurableSet_Icc.prod (measurableSet_Ioc.prod measurableSet_Ioc)
  rw [← a.tube_image pl p,cell_change cart_preserves ms
    (fun _ _ => (a.smooth_tube Λ).differentiable (by norm_num) _) inj,
    ← integral_const_mul]
  exact integral_congr_ae (.of_forall fun z => by
    dsimp only
    rw [a.jac_scaled pl,mul_assoc])

end PhysicalFace

end Opening

end Conduction.PlanarResponse
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
