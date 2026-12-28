/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialConductionPlanarTubeInjective

/-! # A nearest-point description of the normal tubes -/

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

def sheetBand (Ψ : Space ≃ₜ Space) (j : CurvedFace) (Λ R : ℝ) :=
  cthickening R (range fun q => Λ • movedPoint Ψ j q)

namespace PhysicalFace

variable (a : PhysicalFace Ψ j)
include a

theorem compact_face (Λ : ℝ) : IsCompact (range fun q => Λ • movedPoint Ψ j q) := by
  let f (q : Plane) := Λ • movedPoint Ψ j q
  have eq : range f = f '' angularBox := by
    apply Subset.antisymm _ (image_subset_range _ _)
    rintro _ ⟨q,rfl⟩
    obtain ⟨p,h,e,_⟩ := normalTurn Ψ j q
    exact ⟨p,turnBox_sub h,congrArg (Λ • ·) e⟩
  change IsCompact (range f)
  rw [eq]
  exact angularBox_compact.image ((continuous_const (y:=Λ)).smul a.point)

theorem compact_band (Λ R : ℝ) : IsCompact (sheetBand Ψ j Λ R) :=
  (a.compact_face Λ).cthickening

theorem sheet_nearest {x : Space} {Λ : ℝ} (p : 0 ≤ R) (h : x ∈ sheetBand Ψ j Λ R) :
    ∃ q : Plane, dist x (Λ • movedPoint Ψ j q) ≤ R ∧
      ∀ u, dist x (Λ • movedPoint Ψ j q) ≤ dist x (Λ • movedPoint Ψ j u) := by
  obtain ⟨y,⟨q,rfl⟩,eq⟩ := (a.compact_face Λ).exists_infEDist_eq_edist (range_nonempty _) x
  rw [sheetBand,mem_cthickening_iff,eq,edist_dist,ENNReal.ofReal_le_ofReal_iff p] at h
  refine ⟨q,h,fun u => ?_⟩
  rw [← ENNReal.ofReal_le_ofReal_iff dist_nonneg,← edist_dist,← edist_dist,← eq]
  exact infEDist_le_edist_of_mem (mem_range_self u)

theorem nearest_perp {x : Space} {Λ : ℝ} (p : 0 < Λ)
    (h : ∀ u, dist x (Λ • movedPoint Ψ j q) ≤ dist x (Λ • movedPoint Ψ j u))
    (v : Plane) : ⟪x - Λ • movedPoint Ψ j q,fderiv ℝ (movedPoint Ψ j) q v⟫ = 0 := by
  let f (u : Plane) := ‖x - Λ • movedPoint Ψ j u‖^2
  have l : IsLocalMin f q := by
    filter_upwards with u
    simpa only [dist_eq_norm] using pow_le_pow_left₀ dist_nonneg (h u) 2
  have d := ((((a.reg.point_smooth j).differentiable (by norm_num) q).hasFDerivAt.const_smul
    Λ).const_sub x).norm_sq
  have e := DFunLike.congr_fun (d.fderiv.symm.trans l.fderiv_eq_zero) v
  change (2:ℕ) • ⟪x - Λ • movedPoint Ψ j q,-(Λ • fderiv ℝ (movedPoint Ψ j) q v)⟫ = 0 at e
  rw [two_smul,← two_mul,inner_neg_right,real_inner_smul_right] at e
  exact (mul_eq_zero.mp (neg_eq_zero.mp ((mul_eq_zero.mp e).resolve_left two_ne_zero))).resolve_left p.ne'

theorem normal_span {x : Space} (h : ∀ v, ⟪x,fderiv ℝ (movedPoint Ψ j) q v⟫ = 0) :
    ∃ r : ℝ, x = r • outward Ψ j q := by
  let r := ⟪x,outward Ψ j q⟫
  have k : ⟪x-r • outward Ψ j q,outward Ψ j q⟫ = 0 := by
    rw [inner_sub_left,real_inner_smul_left,real_inner_self_eq_norm_sq,a.norm_out,
      one_pow,mul_one]
    exact sub_self r
  obtain ⟨v,e⟩ := Persist.tangent_of_normal_zero (a.point_imm q) (a.norm_out q) (a.perp_out q) k
  refine ⟨r,sub_eq_zero.mp (inner_self_eq_zero (𝕜 := ℝ) |>.mp ?_)⟩
  rw [inner_sub_left,← e,h,real_inner_smul_left,real_inner_comm,a.perp_out,mul_zero,sub_zero]

theorem tube_image {Λ : ℝ} (pl : 0 < Λ) (p : 0 ≤ R) :
    normalTube Ψ j Λ '' normalBox R = sheetBand Ψ j Λ R := by
  apply Subset.antisymm
  · rintro _ ⟨⟨r,q⟩,h,rfl⟩
    refine mem_cthickening_of_dist_le _ _ _ _ (mem_range_self q) ?_
    rw [normalTube,dist_eq_norm,add_sub_cancel_left,norm_smul,a.norm_out,
      mul_one,Real.norm_eq_abs]
    exact abs_le.mpr h.1
  intro x hx
  obtain ⟨q,rq,m⟩ := a.sheet_nearest p hx
  obtain ⟨r,e⟩ := a.normal_span (a.nearest_perp pl m)
  obtain ⟨z,hz,ez,nz⟩ := normalTurn Ψ j q
  rw [dist_eq_norm,e,norm_smul,a.norm_out,mul_one,Real.norm_eq_abs] at rq
  refine ⟨(r,z),⟨abs_le.mp rq,hz⟩,?_⟩
  rw [normalTube,ez,nz,← e,add_sub_cancel]

end PhysicalFace

end Opening

end Conduction.PlanarResponse
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
