/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphWallFiniteEvolutionInteriorPerturb

/-! # Compact smooth compressive data of arbitrarily small positive energy -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow
open Set Filter Topology Fields MeasureTheory Real
open scoped Interval
open PolynomialField Vacuum Design.RationalStellarator Real Rotation
open Harmonic Axis Control Forms Contract CircleEquation
open PlasmaLean.Circular.CoilControl.Newton

namespace Persist.GraphMetric
open Metric PhaseData CoilControl CoilControl.SmoothBoundary
open Fields.QSRank
open scoped RealInnerProductSpace ContDiff
open CurvedFace Frequency
namespace WallPath.Nonlinear

namespace Evolution

open Material WallVacuum

namespace Interior

variable {Ω K D : Set Space} {P : ℝ → Space ≃ₜ Space} {I : Set ℝ}
    {μ p ρ γ t : ℝ} {B V : Space → Space} {x : Space}

def cost (D : Set Space) (μ ρ : ℝ) (V : Space → Space) :=
  ∫ y in D, μ*ρ*‖V y‖^2

theorem cost_scale (D : Set Space) (μ ρ r : ℝ) (V : Space → Space) :
    cost D μ ρ (r • V) = r^2 * cost D μ ρ V := by
  rw [cost,cost,← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with y
  rw [Pi.smul_apply,norm_smul,mul_pow,Real.norm_eq_abs,sq_abs]
  ring

/-- Smooth, compactly supported velocity data with nonzero velocity
and nonzero divergence at a chosen point of the plasma. -/
theorem pulse (op : IsOpen D) (hx : x ∈ D) :
    ∃ V : Space → Space, ContDiff ℝ ∞ V ∧ HasCompactSupport V ∧
      tsupport V ⊆ D ∧ V x ≠ 0 ∧ fieldDiv V x ≠ 0 := by
  obtain ⟨r,p,k⟩ := nhds_basis_closedBall.mem_iff.mp (op.mem_nhds hx)
  let χ : ContDiffBump x := ⟨r/2,r,half_pos p,half_lt_self p⟩
  let W : Space → Space := fun y => y - x + Vacuum.coordVec 0
  have c : ContDiff ℝ ∞ W := (contDiff_id.sub contDiff_const).add contDiff_const
  have a : tsupport (⇑χ • W) ⊆ closedBall x r :=
    (tsupport_smul_subset_left χ W).trans χ.tsupport_eq.le
  refine ⟨⇑χ • W,(show ContDiff ℝ ∞ ⇑χ from χ.contDiff).smul c,
    (isCompact_closedBall _ _).of_isClosed_subset (isClosed_tsupport _) a,a.trans k,?_⟩
  have e : (⇑χ • W) =ᶠ[𝓝 x] W := by
    filter_upwards [closedBall_mem_nhds x χ.rIn_pos] with y hy
    change χ y • W y = W y
    rw [χ.one_of_mem_closedBall hy,one_smul]
  constructor
  · rw [e.self_of_nhds]
    simp [W,Vacuum.coordVec]
  rw [fieldDiv,e.fderiv_eq]
  have d : fderiv ℝ W x = ContinuousLinearMap.id ℝ _ := by
    unfold W
    rw [fderiv_add_const,fderiv_sub_const]
    exact fderiv_id
  rw [d]
  norm_num [divOp,Vacuum.coordVec,Fin.sum_univ_three]

theorem small_pulse (op : IsOpen D) (hx : x ∈ D) (μ ρ : ℝ) {ε : ℝ} (pe : 0 < ε) :
    ∃ V : Space → Space, ContDiff ℝ ∞ V ∧ HasCompactSupport V ∧
      tsupport V ⊆ D ∧ V x ≠ 0 ∧ fieldDiv V x ≠ 0 ∧ cost D μ ρ V < ε := by
  obtain ⟨V,c,k,s,a,z⟩ := pulse op hx
  have m : Continuous (fun r : ℝ => r^2 * cost D μ ρ V) :=
    (continuous_id.pow 2).mul continuous_const
  have g : ∀ᶠ r in 𝓝[>] (0:ℝ), r^2 * cost D μ ρ V < ε :=
    m.continuousWithinAt.eventually (gt_mem_nhds (by simpa using pe))
  obtain ⟨r,h,p⟩ := (g.and self_mem_nhdsWithin).exists
  have n := (show 0 < r from p).ne'
  have l : tsupport (r • V) ⊆ tsupport V := tsupport_smul_subset_right (fun _ => r) V
  refine ⟨r • V,contDiff_const.smul c,
    k.isCompact.of_isClosed_subset (isClosed_tsupport _) l,l.trans s,
    smul_ne_zero n a,?_,(cost_scale D μ ρ r V).trans_lt h⟩
  rw [trace_eq,Function.comp_apply,fderiv_const_smul (c.differentiable (by simp) x),
    map_smul,smul_eq_mul]
  rw [trace_eq,Function.comp_apply] at z
  exact mul_ne_zero n z

end Interior

end Evolution

end WallPath.Nonlinear
end Persist.GraphMetric
end PlasmaLean.Circular.Construction.Flow
