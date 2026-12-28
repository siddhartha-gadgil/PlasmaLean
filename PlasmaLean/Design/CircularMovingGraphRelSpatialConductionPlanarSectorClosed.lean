/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialConductionPlanarSectorSlope

/-! # Closedness and localization of the weighted meridional one-form -/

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

open Forms Vacuum Design.RationalStellarator Rotation
open scoped NNReal

variable {Ψ : Space ≃ₜ Space} {j : CurvedFace} {q : AnglePoint}

open PhaseData Fields.QSRank CurvedFace CoilControl.SmoothBoundary

variable {x : Space} {ρ : ℝ}
namespace SectorProfile

variable (b : SectorProfile ρ) (θ : ℝ)

/-- The ungauged sector form. -/
def raw (x : Space) := b.weight θ x • longitudeField x

/-- Localizing the normal correction itself keeps its differential in
the same angular sector as the original current detector. -/
def potential (χ : Space → ℝ) (x : Space) := b.weight θ x * χ x

def corrected (χ : Space → ℝ) := b.raw θ - gradient (b.potential θ χ)

theorem weight_smooth (h : x ∈ domain) : ContDiffAt ℝ 3 (b.weight θ) x :=
  b.smooth.contDiffAt.comp x (alignment_smooth θ h)

theorem weight_deriv (h : x ∈ domain) :
    ∃ k : ℝ, ∀ y, fderiv ℝ (b.weight θ) x y = k * ⟪longitudeField x,y⟫ := by
  let u := deriv b.f (alignment θ x)
  have a := ((b.smooth.differentiable (by norm_num) _).hasDerivAt).comp_hasFDerivAt x
    ((alignment_smooth θ h).differentiableAt (by norm_num)).hasFDerivAt
  refine ⟨u * ((x 0*sin θ - x 1*cos θ) * (√(r2 x))⁻¹),fun y => ?_⟩
  rw [show fderiv ℝ (b.weight θ) x = _ from a.fderiv]
  change u * fderiv ℝ (alignment θ) x y = _
  rw [alignment_deriv θ h,← mul_assoc u]

private theorem curl_rank {v : Space} {D : Space →L[ℝ] ℝ} (k : ℝ)
    (h : ∀ y, D y = k * ⟪v,y⟫) : curlOp (D.smulRight v) = 0 := by
  refine (curlOp_eq_zero_iff _).mpr (fun i j => ?_)
  simp only [ContinuousLinearMap.smulRight_apply,h,PiLp.smul_apply,smul_eq_mul]
  have dot (i : Fin 3) : ⟪v,coordVec i⟫ = v i := by simp [coordVec]
  rw [dot,dot]
  ring

theorem raw_closed (h : x ∈ domain) :
    ContDiffAt ℝ 2 (b.raw θ) x ∧ fieldCurl (b.raw θ) x = 0 := by
  have w := b.weight_smooth θ h
  have l := longitude_smooth h
  refine ⟨(w.smul l).of_le (by norm_num),?_⟩
  have d := (w.differentiableAt (by norm_num)).hasFDerivAt.smul
    (l.differentiableAt (by norm_num)).hasFDerivAt
  obtain ⟨_,_,sub,_,curl⟩ := longitude_closed
  obtain ⟨k,hk⟩ := b.weight_deriv θ h
  rw [fieldCurl,show fderiv ℝ (b.raw θ) x = _ from d.fderiv,
    CylAlgebra.curlOp_add,CylAlgebra.curlOp_smul,curl _ (sub h),curl_rank k hk,
    smul_zero,add_zero]

variable {χ : Space → ℝ}

theorem corrected_closed (c : ContDiff ℝ 3 χ) (h : x ∈ domain) :
    ContDiffAt ℝ 2 (b.corrected θ χ) x ∧ fieldCurl (b.corrected θ χ) x = 0 := by
  have s : ContDiffAt ℝ 3 (b.potential θ χ) x := (b.weight_smooth θ h).mul c.contDiffAt
  have d : ContDiffAt ℝ 2 (gradient (b.potential θ χ)) x :=
    (InnerProductSpace.toDual ℝ Space).symm.toContinuousLinearEquiv.toContinuousLinearMap.contDiff.contDiffAt.comp
      x (s.fderiv_right (by norm_num))
  obtain ⟨l,k⟩ := b.raw_closed θ h
  refine ⟨l.sub d,?_⟩
  have z := QSLinear.curlOp_fderiv_gradient (s.of_le (by norm_num))
  rw [corrected,fieldCurl,fderiv_sub (l.differentiableAt (by norm_num))
    (d.differentiableAt (by norm_num)),sub_eq_add_neg,← neg_one_smul ℝ
      (fderiv ℝ (gradient (b.potential θ χ)) x),CylAlgebra.curlOp_add,
    CylAlgebra.curlOp_smul,← fieldCurl,k,z,smul_zero,add_zero]

theorem corrected_zero (p : 0 < ρ) (χ : Space → ℝ) (hx : x ∈ domain)
    (off : alignment θ x ≤ 1-ρ) : b.corrected θ χ x = 0 := by
  have m : b.potential θ χ =ᶠ[𝓝 x] fun _ => 0 := by
    filter_upwards [(alignment_smooth θ hx).continuousAt.eventually
      (gt_mem_nhds (show alignment θ x < 1-ρ/2 by linarith))] with y hy
    rw [potential,weight,b.off _ (le_of_lt hy),zero_mul]
  rw [corrected,Pi.sub_apply,raw,weight,b.off _ (by linarith),zero_smul,gradient,
    m.fderiv_eq,fderiv_const_apply,map_zero,sub_zero]

theorem corrected_at (c : ContDiff ℝ 3 χ) (hx : x ∈ domain)
    (z : χ x = 0) :
    b.corrected θ χ x = b.weight θ x • (longitudeField - gradient χ) x := by
  have d : gradient (b.potential θ χ) x = b.weight θ x • gradient χ x := by
    apply ext_inner_right ℝ
    intro v
    rw [inner_gradient_left,show b.potential θ χ = b.weight θ * χ from rfl,
      fderiv_mul ((b.weight_smooth θ hx).differentiableAt (by norm_num))
        (c.differentiable (by norm_num) _),z,zero_smul,add_zero,
      real_inner_smul_left,inner_gradient_left]
    rfl
  rw [corrected,Pi.sub_apply,raw,d,Pi.sub_apply,smul_sub]

end SectorProfile

end Opening

end Conduction.PlanarResponse
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
