/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphWallLinearAuditRegions

/-! # A common smooth inward perturbation with room for convolution -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow
open Set Filter Topology Fields MeasureTheory Real
open scoped Interval
open PolynomialField Vacuum Design.RationalStellarator Real Rotation
open Harmonic Axis Control Forms Contract CircleEquation
open PlasmaLean.Circular.CoilControl.Newton

namespace Persist.GraphMetric
open PhaseData Frequency CoilControl CoilControl.SmoothBoundary CurvedFace
open scoped RealInnerProductSpace ContDiff
open Fields.QSRank
namespace WallLinear
open WallClose

namespace Audit

variable {D : Set Space} {d : Space → ℝ} {B V : Space → Space}

open Metric

theorem Collar.nonneg (c : Collar D B d) {x : Space} (h : x ∈ closure D) : 0 ≤ d x := by
  by_cases m : x ∈ interior D
  · exact (c.positive x m).le
  exact (c.edge x ⟨h,m⟩).zero.ge

theorem Collar.inward (cp : IsCompact (closure D)) (c : Collar D B d) :
    ∃ V : Space → Space, ContDiff ℝ 1 V ∧ ∀ x ∈ frontier D, ∀ v ∈ closedBall (0:Space) 1,
      0 < fderiv ℝ d x (V x + v) := by
  have k : IsCompact (frontier D) := cp.of_isClosed_subset isClosed_frontier frontier_subset_closure
  have a : ContDiff ℝ 1 (fderiv ℝ d) := c.smooth.fderiv_right (by norm_num)
  have m := a.continuous.norm.continuousOn.inv₀
    (s:=frontier D) (fun x hx => norm_ne_zero_iff.mpr (c.edge x hx).regular)
  obtain ⟨L,b⟩ := k.exists_bound_of_continuousOn m
  have z : ContDiff ℝ 1 (_root_.gradient d) :=
    (InnerProductSpace.toDual ℝ Space).symm.contDiff.comp a
  refine ⟨fun x => (L+1) • _root_.gradient d x,(contDiff_const (c:=L+1)).smul z,?_⟩
  intro x hx v hv
  let A := fderiv ℝ d x
  have p : 0 < ‖A‖ := norm_pos_iff.mpr (c.edge x hx).regular
  have e : ‖A‖⁻¹ ≤ L := (le_abs_self _).trans (b x hx)
  have y : 1 < (L+1)*‖A‖ := by
    have j := mul_le_mul_of_nonneg_right e p.le
    rw [inv_mul_cancel₀ p.ne'] at j
    linarith
  have l : -‖A‖ ≤ A v := (abs_le.mp ((A.le_opNorm v).trans
    (mul_le_of_le_one_right p.le (by simpa using hv)))).1
  change 0 < A ((L+1) • _root_.gradient d x + v)
  rw [map_add,map_smul,smul_eq_mul]
  have g : A (_root_.gradient d x) = ‖A‖^2 := by
    rw [show A (_root_.gradient d x) = ⟪_root_.gradient d x,_root_.gradient d x⟫ from
      inner_gradient_left.symm,real_inner_self_eq_norm_sq]
    exact congrArg (· ^ 2) ((InnerProductSpace.toDual ℝ Space).symm.norm_map _)
  rw [g]
  linarith only [mul_lt_mul_of_pos_right y p,l]

def offset (V : Space → Space) (t : ℝ) (x v : Space) := x + t • (V x + v)

theorem positive_offset (c : Collar D B d) {x v : Space} {t : ℝ}
    (h : x ∈ closure D) (p : 0 < t)
    (r : ∀ s ∈ Ioo (0:ℝ) t, 0 < fderiv ℝ d (offset V s x v) (V x + v)) :
    0 < d (offset V t x v) := by
  let f (s : ℝ) := d (offset V s x v)
  let g (s : ℝ) := fderiv ℝ d (offset V s x v) (V x + v)
  have a (s) : HasDerivAt f (g s) s := by
    have b : HasDerivAt (fun z => offset V z x v) (V x+v) s := by
      simpa [offset] using (((hasDerivAt_id' s).smul_const (V x+v)).const_add x)
    exact (c.smooth.differentiable (by norm_num) _).hasFDerivAt.comp_hasDerivAt _ b
  obtain ⟨s,m,e⟩ := exists_hasDerivAt_eq_slope f g p
    (continuous_iff_continuousAt.mpr (fun s => (a s).continuousAt)).continuousOn
    (fun s _ => a s)
  have b : 0 < g s := r s m
  rw [e,sub_zero] at b
  have z := (lt_div_iff₀ p).mp b
  rw [zero_mul,show f 0 = d x by simp [f,offset] ] at z
  exact (c.nonneg h).trans_lt (sub_pos.mp z)

end Audit
end WallLinear
end Persist.GraphMetric
end PlasmaLean.Circular.Construction.Flow
