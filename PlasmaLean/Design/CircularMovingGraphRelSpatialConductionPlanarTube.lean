/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialConductionPlanarTorusPair

/-! # Normal tubes of the corrected three-dimensional faces -/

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

/-- The normal displacement stays in physical units, while only the
base surface is dilated. -/
def normalTube (Ψ : Space ≃ₜ Space) (j : CurvedFace) (Λ : ℝ) (p : BoxPoint) :=
  Λ • movedPoint Ψ j p.2 + p.1 • outward Ψ j p.2

def turnBox : Set Plane := Ioc 0 (2*π) ×ˢ Ioc 0 (2*π)

def normalBox (R : ℝ) : Set BoxPoint := Icc (-R) R ×ˢ turnBox

theorem turnBox_sub : turnBox ⊆ angularCell :=
  prod_mono Ioc_subset_Icc_self Ioc_subset_Icc_self

theorem normalTube_base (Ψ : Space ≃ₜ Space) (j : CurvedFace) (q : Plane) :
    normalTube Ψ j 1 (0,q) = movedPoint Ψ j q := by simp [normalTube]

theorem normalTube_scale (Ψ : Space ≃ₜ Space) (j : CurvedFace) {Λ : ℝ} (h : Λ ≠ 0)
    (p : BoxPoint) :
    normalTube Ψ j Λ p = Λ • normalTube Ψ j 1 (p.1/Λ,p.2) := by
  rw [normalTube,normalTube,smul_add,one_smul,smul_smul,mul_div_cancel₀ _ h]

theorem normalTurn (Ψ : Space ≃ₜ Space) (j : CurvedFace) (q : Plane) :
    ∃ p ∈ turnBox, movedPoint Ψ j p = movedPoint Ψ j q ∧
      outward Ψ j p = outward Ψ j q := by
  obtain ⟨m,hm,_⟩ := existsUnique_sub_zsmul_mem_Ioc two_pi_pos q.1 0
  obtain ⟨n,hn,_⟩ := existsUnique_sub_zsmul_mem_Ioc two_pi_pos q.2 0
  rw [zero_add] at hm hn
  let p : Plane := (q.1 - m • (2*π), q.2 - n • (2*π))
  let v : Plane := (2*π*m,2*π*n)
  have eq : p + v = q := by ext <;> simp [p,v,zsmul_eq_mul,mul_comm]
  have k : j.toTestFace.map p = j.toTestFace.map q := by
    rw [← eq]
    exact (periodic_add_int j.emb.periodicTorus.torusMap_add_θ
      j.emb.periodicTorus.torusMap_add_φ p m n).symm
  exact ⟨p,⟨hm,hn⟩,congrArg Ψ k,congrArg Neg.neg (movedNormal_descends Ψ j _ _ k)⟩

namespace PhysicalFace

variable (a : PhysicalFace Ψ j)
include a

theorem norm_out (q : Plane) : ‖outward Ψ j q‖ = 1 := by
  rw [outward,norm_neg,a.reg.normal_unit]

theorem perp_out (q h : Plane) : ⟪fderiv ℝ (movedPoint Ψ j) q h,outward Ψ j q⟫ = 0 := by
  rw [outward,inner_neg_right,a.reg.tangent_perp j (K := movedPoint Ψ j)
    (fun _ => rfl) q ⟨h,rfl⟩,neg_zero]

theorem point_imm (q : Plane) : Function.Injective (fderiv ℝ (movedPoint Ψ j) q) := by
  obtain ⟨_,_,emb,m⟩ := a.shape
  rw [m]
  exact emb.immersion q

theorem smooth_tube (Λ : ℝ) : ContDiff ℝ 9 (normalTube Ψ j Λ) :=
  ((contDiff_const (c := Λ)).smul ((a.reg.point_smooth j).comp contDiff_snd)).add
    (contDiff_fst.smul ((a.reg.normal_smooth j).neg.comp contDiff_snd))

theorem deriv_tube (Λ : ℝ) (p d : BoxPoint) :
    fderiv ℝ (normalTube Ψ j Λ) p d =
      Λ • fderiv ℝ (movedPoint Ψ j) p.2 d.2 +
        (p.1 • fderiv ℝ (outward Ψ j) p.2 d.2 + d.1 • outward Ψ j p.2) := by
  have m := ((a.reg.point_smooth j).differentiable (by norm_num) p.2).hasFDerivAt.comp p
    (hasFDerivAt_snd (𝕜 := ℝ))
  have n := ((a.reg.normal_smooth j).neg.differentiable (by norm_num) p.2).hasFDerivAt.comp p
    (hasFDerivAt_snd (𝕜 := ℝ))
  have k := (m.const_smul Λ).add ((hasFDerivAt_fst (𝕜 := ℝ)).smul n)
  exact DFunLike.congr_fun k.fderiv d

theorem imm_tube (q : Plane) :
    Function.Injective (fderiv ℝ (normalTube Ψ j 1) (0,q)) := by
  intro v w e
  rw [a.deriv_tube,a.deriv_tube,one_smul,one_smul,zero_smul,zero_smul,zero_add,zero_add] at e
  have h := congrArg (fun z => ⟪z,outward Ψ j q⟫) e
  simp only [inner_add_left,a.perp_out,real_inner_smul_left,real_inner_self_eq_norm_sq,
    a.norm_out,one_pow,mul_one,zero_add] at h
  rw [h] at e
  exact Prod.ext h (a.point_imm _ (add_right_cancel e))

end PhysicalFace

end Opening

end Conduction.PlanarResponse
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
