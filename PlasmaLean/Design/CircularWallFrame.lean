/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularJumpEndpoints

/-! # A uniform covector estimate for a transverse pair of tangent fields -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow

open Set Fields Real
open PolynomialField Vacuum Design.RationalStellarator Rotation
open Harmonic Axis Control Forms Contract CircleEquation
open PlasmaLean.Circular.CoilControl.Newton

namespace Persist

open Metric Filter Topology

theorem frame_det {u v : Plane} (h : ∀ l : ℝ, v ≠ l • u) (hu : u ≠ 0) :
    InvariantGraph.area u v ≠ 0 := by
  intro eq
  unfold InvariantGraph.area at eq
  by_cases hx : u.1 = 0
  · have hy : u.2 ≠ 0 := fun e => hu (Prod.ext hx e)
    apply h (v.2/u.2)
    ext
    · simp only [Prod.smul_fst,smul_eq_mul,hx,mul_zero]
      rw [hx,zero_mul,zero_sub,neg_eq_zero] at eq
      exact (mul_eq_zero.mp eq).resolve_left hy
    · exact (div_mul_cancel₀ _ hy).symm
  · apply h (v.1/u.1)
    ext
    · exact (div_mul_cancel₀ _ hx).symm
    · simp only [Prod.smul_snd,smul_eq_mul]
      field_simp
      linarith

private theorem frame_separates {u v : Plane} (d : InvariantGraph.area u v ≠ 0)
    {p : Plane →L[ℝ] ℝ} (hp : ‖p‖ = 1) : 0 < |p u| + |p v| := by
  by_contra! le
  have a : p u = 0 := abs_nonpos_iff.mp (by linarith [abs_nonneg (p v)])
  have b : p v = 0 := abs_nonpos_iff.mp (by linarith [abs_nonneg (p u)])
  have zero : p = 0 := by
    apply ContinuousLinearMap.ext
    intro y
    have e : InvariantGraph.area u v • y =
        InvariantGraph.area y v • u + InvariantGraph.area u y • v := by
      ext <;> simp [InvariantGraph.area] <;> ring
    have f := congrArg p e
    rw [map_smul,map_add,map_smul,map_smul,a,b,smul_zero,smul_zero,add_zero,
      smul_eq_mul] at f
    exact (mul_eq_zero.mp f).resolve_left d
  simp [zero] at hp

theorem wall_frame {C : Set Plane} {U V : Plane → Plane}
    (cp : IsCompact C) (cu : Continuous U) (cv : Continuous V)
    (h : ∀ z ∈ C, ∀ l : ℝ, V z ≠ l • U z) (hu : ∀ z ∈ C, U z ≠ 0) :
    ∃ c : ℝ, 0 < c ∧ ∀ z ∈ C, ∀ p : Plane →L[ℝ] ℝ, c * ‖p‖ ≤ |p (U z)| + |p (V z)| := by
  let S := sphere (0 : Plane →L[ℝ] ℝ) 1
  let F := fun y : Plane × (Plane →L[ℝ] ℝ) => |y.2 (U y.1)| + |y.2 (V y.1)|
  have cf : Continuous F := (continuous_snd.clm_apply (cu.comp continuous_fst)).abs.add
    (continuous_snd.clm_apply (cv.comp continuous_fst)).abs
  obtain ⟨c,pc,bound⟩ : ∃ c : ℝ, 0 < c ∧ ∀ y ∈ C ×ˢ S, c ≤ F y := by
    rcases (C ×ˢ S).eq_empty_or_nonempty with e|ne
    · exact ⟨1,one_pos,by simp [e]⟩
    obtain ⟨y,hy,low⟩ := (cp.prod (isCompact_sphere _ _)).exists_isMinOn ne cf.continuousOn
    exact ⟨F y,frame_separates (frame_det (h _ hy.1) (hu _ hy.1))
      (by simpa [S,mem_sphere] using hy.2),fun _ hz => low hz⟩
  refine ⟨c,pc,?_⟩
  intro z hz p
  by_cases e : p = 0
  · simp [e]
  let a := ‖p‖⁻¹ • p
  have ha : a ∈ S := by
    rw [show S = sphere (0 : Plane →L[ℝ] ℝ) 1 by rfl,mem_sphere,dist_zero_right]
    exact norm_smul_inv_norm (𝕜 := ℝ) e
  have step := mul_le_mul_of_nonneg_right (bound (z,a) ⟨hz,ha⟩) (norm_nonneg p)
  have eq : ‖p‖ • a = p := smul_inv_smul₀ (norm_ne_zero_iff.mpr e) _
  apply step.trans_eq
  conv => rhs; rw [← eq]
  simp [F,abs_mul,abs_of_nonneg (norm_nonneg p),mul_add,mul_comm]

end Persist

end PlasmaLean.Circular.Construction.Flow
