/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphWallLinearAuditSwap

/-! # An explicit first-order bound for weak smoothing errors -/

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

namespace Mollify

variable {D : Set Space} {d : Space → ℝ} {B V : Space → Space} {t : ℝ}
  {X R : ShellL2 D} {w : L2box D ℝ}

open Metric
variable {G : Space → ℝ} {L : ℝ}
variable {M C : ℝ} {x y : Space}
variable {A : Space → Space}

theorem column_estimate (cp : IsCompact (closure D)) (md : MeasurableSet D)
    (c : Continuous A) (b : Growth D V B M) (q : 0 ≤ L)
    (a : ∀ x ∈ D, ∀ y ∈ D, ‖A x - A y‖ ≤ L * ‖x - y‖)
    (X : ShellL2 D) (p : 0 < t) (h : Centered D V t) (hy : y ∈ D) :
    ‖(∫ x in D, probe V t X A x y) - ⟪X y,A y⟫‖ ≤ L * ((1+M)*t) * ‖X y‖ := by
  have m : Continuous (fun x => mask V t x y) :=
    (smooth_kernel t).continuous.comp (continuous_id.sub continuous_const)
  have i : Integrable (fun x => mask V t x y * (L * ((1+M)*t) * ‖X y‖))
      (volume.restrict D) :=
    ((m.mul continuous_const).continuousOn.integrableOn_compact cp).mono_set subset_closure
  rw [column_test cp c X p h hy]
  refine (norm_integral_le_of_norm_le i ?_).trans_eq ?_
  case refine_2 => rw [integral_mul_const,column_total p h hy,one_mul]
  filter_upwards [ae_restrict_mem md] with x hx
  by_cases k : ‖x - point V t y‖ ≤ t
  · have z : 0 ≤ mask V t x y := nonneg p _
    rw [norm_mul,Real.norm_eq_abs,abs_of_nonneg z]
    apply mul_le_mul_of_nonneg_left _ z
    exact (norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right ((a x hx y hy).trans
      (mul_le_mul_of_nonneg_left (b.radius p hy k) q)) (norm_nonneg _))
  have e : mask V t x y = 0 := (far p (lt_of_not_ge k)).eq_of_nhds
  simp [e]

theorem rate (s : WallPath.Side D B) (r : ContDiff ℝ 1 V)
    (X : ShellL2 D) (c : ContDiff ℝ 1 A) :
    ∃ C : ℝ, ∀ t : ℝ, 0 < t → Centered D V t →
      ‖(∫ x in D, ⟪motion V t X x,A x⟫) - ∫ x in D, ⟪X x,A x⟫‖ ≤ C * t := by
  obtain ⟨M,b⟩ := growth s r
  obtain ⟨L,q,a⟩ := test_lip s.cp c
  refine ⟨L * (1+M) * ∫ y in D, ‖X y‖,?_⟩
  intro t p h
  have j := (probe_int s.cp r p X c.continuous).integral_prod_right
  have k := test_int (mem s.cp c.continuous) X
  rw [swap s.cp r p X c.continuous]
  refine Eq.trans_le (congrArg norm (integral_sub j k).symm) ?_
  refine (norm_integral_le_of_norm_le ((local_int s.cp X).norm.const_mul (L * ((1+M)*t)))
    ((ae_restrict_mem s.md).mono fun _ hy =>
      column_estimate s.cp s.md c.continuous b q a X p h hy)).trans_eq ?_
  rw [integral_const_mul]
  ring

end Mollify

end Audit
end WallLinear
end Persist.GraphMetric
end PlasmaLean.Circular.Construction.Flow
