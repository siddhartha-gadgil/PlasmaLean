/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelColumnKineticClosed

/-! # Product tests for local three-dimensional kinetic limits -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Column
open Fields MeasureTheory Set Filter Topology Metric MaxwellGroup Flight Flight.Species Average
open Kernel.Local.Reaction Planar
open scoped RealInnerProductSpace ContDiff NNReal ENNReal

variable {T e L b : ℝ} {d : Calibrated} {P : Parameters} {ν : Fin 6 → Space → ℝ}
    {E B : ℝ × Space → Space} {u₀ : Space → Cell} {g : Fin 6 → Spacetime → Space → ℝ}
    {ψ : ℝ × Space → ℝ} {f : Species.Momentum → ℝ}
variable {s : Rel.Transfer.Sensors}

theorem terminal_gate (p : 2 < b) (t : 0 ≤ T) :
    ∃ φ : TestDomain → ℝ, ContDiff ℝ 2 φ ∧ HasCompactSupport φ ∧
      (∀ x, φ (T,x) = 0) ∧ (∀ z, φ z ≠ 0 → ‖z.2‖ < b) ∧
      ∀ z, z.1 ∈ Icc 0 T → ‖z.2‖ ≤ b-1/8 → φ z = T-z.1 ∧ ‖fderiv ℝ φ z‖ ≤ 1 := by
  let a : ContDiffBump (0:ℝ) := ⟨T+1,T+2,by linarith,by linarith⟩
  let r : ContDiffBump (0:Space) := ⟨b-1/16,b,by linarith,by linarith⟩
  let φ (z : TestDomain) := a z.1 * r z.2 * (T-z.1)
  have sb (z) (h : φ z ≠ 0) : ‖z.2‖ < b := by
    exact mem_ball_zero_iff.mp (show z.2 ∈ ball 0 r.rOut by
      rw [← r.support_eq]
      exact right_ne_zero_of_mul (left_ne_zero_of_mul h))
  refine ⟨φ,((a.contDiff.comp contDiff_fst).mul (r.contDiff.comp contDiff_snd)).mul
    (contDiff_const.sub contDiff_fst),?_,fun x => by simp [φ],sb,?_⟩
  · apply HasCompactSupport.of_support_subset_isCompact
      (a.hasCompactSupport.isCompact.prod (isCompact_closedBall (0:Space) b))
    intro z hz
    exact ⟨subset_tsupport _ (left_ne_zero_of_mul (left_ne_zero_of_mul hz)),
      mem_closedBall_zero_iff.mpr (sb z hz).le⟩
  intro z hz m
  have oa : z.1 ∈ ball (0:ℝ) a.rIn := by
    rw [mem_ball_zero_iff,Real.norm_of_nonneg hz.1]
    exact hz.2.trans_lt (lt_add_one _)
  have or' : z.2 ∈ ball (0:Space) r.rIn :=
    mem_ball_zero_iff.mpr (m.trans_lt (show b-1/8 < b-1/16 by linarith))
  have eq : φ =ᶠ[𝓝 z] fun y => T-y.1 := by
    filter_upwards [continuous_fst.continuousAt.eventually (a.eventuallyEq_one_of_mem_ball oa),
      continuous_snd.continuousAt.eventually (r.eventuallyEq_one_of_mem_ball or')] with y h j
    simp [φ,h,j]
  refine ⟨eq.eq_of_nhds,?_⟩
  rw [eq.fderiv_eq]
  have a1 := ((ContinuousLinearMap.fst ℝ ℝ Space).hasFDerivAt (x:=z)).const_sub T
  erw [a1.fderiv,norm_neg]
  apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
  intro x
  rw [one_mul]
  exact norm_fst_le _

end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Column
