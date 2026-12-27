/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelColumnAdjointCut

/-! # Uniform momentum and angular derivatives of the correction -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Column.Change
open Fields MeasureTheory Set Filter Topology Real Metric Compensated
open scoped RealInnerProductSpace ContDiff
open Rel.Kernel

namespace Corrector
variable {α B ε : ℝ} {p E V A : Space} (a : Corrector α B)

theorem g_size (ε : ℝ) (e : ‖E‖ ≤ B) (l : 0 < ‖p‖) (u : ‖p‖ ≤ B) :
    |g ε a.H E p| ≤ a.C^2 * ‖p‖^2 := by
  change |k ε a.H ‖p‖ * ⟪p,E⟫| ≤ _
  rw [abs_mul]
  refine (mul_le_mul (a.coeff ε l u).2.1 ((abs_real_inner_le_norm _ _).trans
    (mul_le_mul_of_nonneg_left (e.trans a.dominates) l.le)) (abs_nonneg _)
      (mul_nonneg a.positive.le l.le)).trans_eq ?_
  ring

theorem rot_size (ε : ℝ) (e : ‖E‖ ≤ B) (l : 0 < ‖p‖) (u : ‖p‖ ≤ B) (i : Fin 3) :
    |rot i (g ε a.H E) p| ≤ a.C^2 * ‖p‖^2 := by
  rw [rot_correction,abs_mul]
  refine (mul_le_mul (a.coeff ε l u).2.1 ((abs_real_inner_le_norm _ _).trans
    (mul_le_mul (axisVelocity_le p i) (e.trans a.dominates) (norm_nonneg _) l.le))
    (abs_nonneg _) (mul_nonneg a.positive.le l.le)).trans_eq ?_
  ring

theorem dg_size (ε : ℝ) (e : ‖E‖ ≤ B) (l : 0 < ‖p‖) (u : ‖p‖ ≤ B) (A V : Space) :
    |dg ε a.H E p A V| ≤ 4 * a.C^2 * ‖p‖ * ‖V‖ + a.C * ‖p‖^2 * ‖A‖ := by
  obtain ⟨_,b,c⟩ := a.coeff ε l u
  have j : |⟪p,V⟫ / ‖p‖| ≤ ‖V‖ := by
    rw [abs_div,abs_of_pos l,div_le_iff₀ l,mul_comm]
    exact abs_real_inner_le_norm p V
  have cp := a.positive
  have m (x : Space) : |⟪x,E⟫| ≤ ‖x‖*a.C :=
    (abs_real_inner_le_norm _ _).trans
      (mul_le_mul_of_nonneg_left (e.trans a.dominates) (norm_nonneg _))
  refine (abs_add_le _ _).trans ?_
  simp only [abs_mul]
  refine (add_le_add (mul_le_mul (mul_le_mul c j (abs_nonneg _) (by positivity))
    (m p) (abs_nonneg _) (by positivity))
    (mul_le_mul b ((abs_add_le _ _).trans
      (add_le_add (abs_real_inner_le_norm p A) (m V))) (abs_nonneg _) (by positivity))).trans_eq ?_
  ring

/-- In particular, the momentum derivative of g is O(r) uniformly in ε. -/
theorem grad_size (ε : ℝ) (e : ‖E‖ ≤ B) (l : 0 < ‖p‖) (u : ‖p‖ ≤ B) :
    ‖fderiv ℝ (g ε a.H E) p‖ ≤ 4 * a.C^2 * ‖p‖ := by
  have dp : DifferentiableAt ℝ (g ε a.H E) p :=
    ((g_smooth a.regular ε E l).comp p (contDiffAt_const.prodMk contDiffAt_id)).differentiableAt
      (by simp)
  apply ContinuousLinearMap.opNorm_le_of_unit_norm (by positivity)
  intro V hv
  let z (t : ℝ) := p+t • V
  have zp : z 0 = p := by simp [z]
  have dz : HasDerivAt z V 0 := by
    simpa [z] using (((hasDerivAt_id' (0:ℝ)).smul_const V).const_add p)
  have d' : HasFDerivAt (g ε a.H E) (fderiv ℝ (g ε a.H E) p) (z 0) :=
    zp.symm ▸ dp.hasFDerivAt
  have eq := (d'.comp_hasDerivAt 0 dz).unique
    (g_deriv (ε:=ε) (H:=a.H) dz (hasDerivAt_const _ E)
      (by rwa [zp]) (by rw [zp]; exact (a.coeff ε l u).1))
  rw [zp] at eq
  rw [eq,Real.norm_eq_abs]
  simpa [hv] using a.dg_size ε e l u 0 V

end Corrector
end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Column.Change
