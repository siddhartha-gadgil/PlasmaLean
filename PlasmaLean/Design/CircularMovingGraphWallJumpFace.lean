/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphWallJumpNormal

/-! # Two-sided pressure cancellation at a closed interface -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow
open Set Filter Topology Fields MeasureTheory Real
open PolynomialField Vacuum Design.RationalStellarator Real Rotation
open Harmonic Axis Control Forms Contract CircleEquation
open PlasmaLean.Circular.CoilControl.Newton
open PhaseData Stress Metric Persist
namespace Persist.GraphMetric
open CoilControl SmoothBoundary Frequency CurvedFace
open scoped RealInnerProductSpace


namespace WallPath

variable {V B : Space → Space} {D : Set Space}
variable {X Y : Space → Space} {x n : Space} {K N : Map3} {p q : ℝ}

variable {Ψ : Space ≃ₜ Space} {i : CurvedFace} {U T : Set Space}

private theorem end_cont (reg : RegularMove Ψ) (mk : movedPoint Ψ i = K)
    (cv : ContDiff ℝ 2 V) (op : IsOpen U) (cb : ContDiffOn ℝ 1 B U) (inc : range K ⊆ U)
    (curl : ∀ z, fieldCurl B (K z) = 0) (tan : ∀ z, ⟪B (K z),movedNormal Ψ i z⟫ = 0)
    (p : ℝ) : Continuous (fun z => movedArea Ψ i z *
      ⟪endFlux V B p (K z),movedNormal Ψ i z⟫) := by
  have ck : Continuous K := mk ▸ (reg.point_smooth i).continuous
  have e (z) := endFlux_normal (cv.differentiable (by norm_num) (K z))
    ((cb.contDiffAt (op.mem_nhds (inc (mem_range_self z)))).differentiableAt one_ne_zero)
    (curl z) (tan z) p
  simp_rw [e]
  have cvk := cv.continuous.comp ck
  have cbk := cb.continuousOn.comp_continuous ck (fun z => inc (mem_range_self z))
  have dn := (reg.normal_smooth i).continuous
  have cdb := (cb.continuousOn_fderiv_of_isOpen op le_rfl).comp_continuous ck
    (fun z => inc (mem_range_self z))
  have ct : Continuous (fun z => total B p (K z)) :=
    ((cbk.inner cbk).div_const _).add continuous_const
  exact (reg.area_smooth i).continuous.mul (((cvk.inner dn).neg.mul
    ((cdb.clm_apply cvk).inner cbk)).sub (ct.mul (((volume_smooth cv).continuous.comp ck).inner dn)))

theorem face_jump (reg : RegularMove Ψ) (mk : movedPoint Ψ i = K)
    (inj : ∀ z, Function.Injective (fderiv ℝ K z)) (cv : ContDiff ℝ 2 V)
    (ou : IsOpen U) (ot : IsOpen T) (cx : ContDiffOn ℝ 1 X U)
    (cy : ContDiffOn ℝ 1 Y T) (sub : range K ⊆ U ∩ T)
    (ax : ∀ z, fieldCurl X (K z) = 0) (ay : ∀ z, fieldCurl Y (K z) = 0)
    (tx : ∀ z, ∃ v, fderiv ℝ K z v = X (K z)) (ty : ∀ z, ∃ v, fderiv ℝ K z v = Y (K z))
    (bal : ∀ z, total X p (K z) = total Y q (K z))
    {f : Label} (proj : ∀ z, ⟪V (movedPoint Ψ i z),movedNormal Ψ i z⟫ = f z) :
    movedFlux Ψ i (stress V Y q) - movedFlux Ψ i (stress V X p) = 0 ∧
    movedFlux Ψ i (endFlux V Y q) - movedFlux Ψ i (endFlux V X p) =
      Load.potential (normalJump K (movedNormal Ψ i) X Y) f := by
  have nx (z) := reg.tangent_perp i (K := K) (congrFun mk) z (tx z)
  have ny (z) := reg.tangent_perp i (K := K) (congrFun mk) z (ty z)
  have cm := end_cont reg mk cv ou cx (sub.trans inter_subset_left) ax nx p
  have cn := end_cont reg mk cv ot cy (sub.trans inter_subset_right) ay ny q
  simp only [movedFlux,reg.flux_eq,mk]
  constructor
  · apply sub_eq_zero.mpr
    apply integral_congr_ae
    filter_upwards with z
    simp only [stress,inner_sub_left,real_inner_smul_left,ny,nx,mul_zero,bal]
  rw [← integral_sub (cell_integrable cn) (cell_integrable cm),Load.potential]
  apply integral_congr_ae
  filter_upwards with z
  have dx := (cx.contDiffAt (ou.mem_nhds (sub (mem_range_self z)).1)).differentiableAt one_ne_zero
  have dy := (cy.contDiffAt (ot.mem_nhds (sub (mem_range_self z)).2)).differentiableAt one_ne_zero
  have dv := cv.differentiable (by norm_num) (K z)
  have dk : DifferentiableAt ℝ K z := mk ▸ (reg.point_smooth i).differentiable (by norm_num) z
  have eq := pressure_normal dk (inj z) (reg.normal_unit i z)
    (fun w => reg.tangent_perp i (K := K) (congrFun mk) z ⟨w,rfl⟩) dx dy bal (V (K z))
  have area : faceJac K z = movedArea Ψ i z := by rw [← mk,reg.face_area]
  have ez := proj z
  rw [mk] at ez
  rw [endFlux_normal dv dy (ay z) (ny z),endFlux_normal dv dx (ax z) (nx z),
    bal,normalJump,area,← ez]
  rw [pressure_rate dx dy] at eq
  linear_combination movedArea Ψ i z * ⟪V (K z),movedNormal Ψ i z⟫ * eq

end WallPath

end Persist.GraphMetric
end PlasmaLean.Circular.Construction.Flow
