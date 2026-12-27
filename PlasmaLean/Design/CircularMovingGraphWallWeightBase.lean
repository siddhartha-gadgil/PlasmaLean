/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphWallVacuum
public import TauCeti.Analysis.Calculus.ContinuousLinearMapInverse

/-! # Weighted minimization and linear response in a fixed conducting wall -/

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


namespace WallVacuum

namespace Weighted

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (N : Submodule ℝ E) [N.HasOrthogonalProjection]

/-- Restriction of the weight to the allowed subspace, with the identity on the
orthogonal component of the output. -/
def system (M : E →L[ℝ] E) :=
  ContinuousLinearMap.id ℝ E + N.starProjection.comp (M - ContinuousLinearMap.id ℝ E)

def solution (M : E →L[ℝ] E) (b : E) := (system N M).inverse b

theorem system_id : system N (ContinuousLinearMap.id ℝ E) = ContinuousLinearMap.id ℝ E := by
  simp [system]

theorem at_id (b : E) : solution N (ContinuousLinearMap.id ℝ E) b = b := by
  simp [solution,system_id]

theorem system_inv : (system N (ContinuousLinearMap.id ℝ E)).IsInvertible := by
  rw [system_id]
  exact ⟨ContinuousLinearEquiv.refl ℝ E,rfl⟩

theorem near [CompleteSpace E] : ∀ᶠ M in 𝓝 (ContinuousLinearMap.id ℝ E),
    (system N M).IsInvertible ∧ ‖M - ContinuousLinearMap.id ℝ E‖ < 1 := by
  have c : Continuous (system N) := by unfold system; fun_prop
  exact ((c.continuousAt.eventually (system_inv N).eventually_nhds)).and
    (by
      filter_upwards [ball_mem_nhds (ContinuousLinearMap.id ℝ E) zero_lt_one] with M h
      rwa [← dist_eq_norm])

variable {N} {M : E →L[ℝ] E} {b : E}

theorem equations (inv : (system N M).IsInvertible) (hb : b ∈ Nᗮ) :
    solution N M b - b ∈ N ∧ M (solution N M b) ∈ Nᗮ := by
  let u := solution N M b
  have e : u + N.starProjection (M u - u) = b := inv.self_apply_inverse b
  have d : u - b = -N.starProjection (M u - u) := by
    rw [← e]; abel
  refine ⟨d.symm ▸ N.neg_mem (N.starProjection_apply_mem _),?_⟩
  apply N.starProjection_apply_eq_zero_iff.mp
  change N.starProjection (M u) = 0
  have a := congrArg N.starProjection e
  rw [map_add,N.starProjection_eq_self_iff.mpr (N.starProjection_apply_mem _),
    map_sub,N.starProjection_apply_eq_zero_iff.mpr hb] at a
  exact by simpa [add_comm] using a

theorem positive (sm : ‖M - ContinuousLinearMap.id ℝ E‖ < 1) (z : E) (nz : z ≠ 0) :
    0 < ⟪M z,z⟫ := by
  have p := norm_pos_iff.mpr nz
  have h := (abs_real_inner_le_norm ((M - ContinuousLinearMap.id ℝ E) z) z).trans
    (mul_le_mul_of_nonneg_right ((M - ContinuousLinearMap.id ℝ E).le_opNorm z) p.le)
  change |⟪M z - z,z⟫| ≤ _ at h
  rw [inner_sub_left,
    real_inner_self_eq_norm_sq] at h
  linarith [(abs_le.mp h).1,mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_right sm p) p]

/-- Explicit inverse formula for the correction, which lies in the invisible space. -/
theorem formula (inv : (system N M).IsInvertible) (hb : b ∈ Nᗮ) :
    solution N M b = b - (system N M).inverse (N.starProjection (M b)) := by
  have e : system N M b = b + N.starProjection (M b) := by
    change b + N.starProjection (M b - b) = _
    rw [map_sub,N.starProjection_apply_eq_zero_iff.mpr hb,sub_zero]
  have a := inv.inverse_apply_self b
  rw [e,map_add] at a
  exact eq_sub_of_add_eq a

theorem split (inv : (system N M).IsInvertible) (hb : b ∈ Nᗮ)
    (sym : ∀ x y, ⟪M x,y⟫ = ⟪M y,x⟫) {w : E} (hw : w-b ∈ N) :
    let u := solution N M b
    ⟪M w,w⟫ = ⟪M u,u⟫ + ⟪M (w-u),w-u⟫ := by
  intro u
  have hu : w-u ∈ N := by
    simpa using N.sub_mem hw (equations inv hb).1
  have orth : ⟪M u,w-u⟫ = 0 :=
    Submodule.inner_left_of_mem_orthogonal hu (equations inv hb).2
  have e : ⟪M (w-u),u⟫ = 0 := (sym _ _).trans orth
  conv_lhs => rw [show w = u + (w-u) by abel]
  rw [map_add,inner_add_left,inner_add_right,inner_add_right,orth,e,zero_add,add_zero]

theorem unique (inv : (system N M).IsInvertible) (hb : b ∈ Nᗮ)
    (sm : ‖M - ContinuousLinearMap.id ℝ E‖ < 1)
    (sym : ∀ x y, ⟪M x,y⟫ = ⟪M y,x⟫) {w : E} (hw : w-b ∈ N) (ne : w ≠ solution N M b) :
    ⟪M (solution N M b),solution N M b⟫ < ⟪M w,w⟫ := by
  rw [split inv hb sym hw]
  exact lt_add_of_pos_right _ (positive sm _ (sub_ne_zero.mpr ne))

variable (N) [CompleteSpace E] {W : ℝ → E →L[ℝ] E} {A : E →L[ℝ] E}

theorem rate (b : E) (d : HasDerivAt W A 0) (e : W 0 = ContinuousLinearMap.id ℝ E) :
    HasDerivAt (fun t => solution N (W t) b) (-N.starProjection (A b)) 0 := by
  have h : HasDerivAt (fun t => system N (W t)) (N.starProjection.comp A) 0 := by
    have f := (hasDerivAt_const (0:ℝ) N.starProjection).clm_comp
      (d.sub_const (ContinuousLinearMap.id ℝ E))
    simpa [system] using f.const_add (ContinuousLinearMap.id ℝ E)
  have inv : (system N (W 0)).IsInvertible := by rw [e]; exact system_inv N
  simpa only [solution,e,system_id,ContinuousLinearMap.inverse_id,
    ContinuousLinearMap.id_apply,ContinuousLinearMap.comp_apply,zero_sub] using
    h.clm_inverse_apply_of_completeSpace inv (hasDerivAt_const (0:ℝ) b)

theorem weighted_rate (b : E) (d : HasDerivAt W A 0) (e : W 0 = ContinuousLinearMap.id ℝ E) :
    HasDerivAt (fun t => W t (solution N (W t) b)) (A b - N.starProjection (A b)) 0 := by
  simpa only [e,at_id,ContinuousLinearMap.id_apply,sub_eq_add_neg,add_comm] using
    d.clm_apply (rate N b d e)

end Weighted

end WallVacuum

end Persist.GraphMetric
end PlasmaLean.Circular.Construction.Flow
