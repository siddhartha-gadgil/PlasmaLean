/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphAuditSweepClock
public import PlasmaLean.Design.CircularMovingGraphAuditSweepAction

/-! # An orbit stays on the positive-radius branch -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow
open PolynomialField Vacuum Design.RationalStellarator Real Rotation
open Set Metric Harmonic Axis Fields CoilControl PhaseData SmoothBoundary
open Filter Topology MeasureTheory
open scoped RealInnerProductSpace Classical Topology Interval
open Control Forms Contract CircleEquation
open PlasmaLean.Circular.CoilControl.Newton
open PhaseData Stress Persist
namespace Persist
open GraphMetric

namespace BandAction

variable {a : ℝ} {B : Space → Space}

theorem Window.radial (d : Window B a) {t : ℝ} {z : Plane}
    (p : 0 < 1 + z.1) (m : infDist (Persist.point (t,z)) mirrorAxis < a) :
    (t,z) ∈ tube a := by
  rw [Persist.point,axis_distance t z p] at m
  exact (Real.sqrt_lt' d.pos).mp m

theorem Window.path (d : Window B a) {z : Plane} (mz : z ∈ ball (0:Plane) a)
    {X : ℝ → Plane} (st : X 0 = z) (ct : ContinuousOn X (Icc (0:ℝ) (2*π)))
    (m : ∀ t ∈ Icc (0:ℝ) (2*π), infDist (Persist.point (t,X t)) mirrorAxis < a)
    {t : ℝ} (ht : t ∈ Icc (0:ℝ) (2*π)) : (t,X t) ∈ tube a := by
  have p0 : 0 < 1 + (X 0).1 := by
    rw [st]
    have e : |z.1| < a := by
      simp only [mem_ball,dist_zero_right,Prod.norm_def,max_lt_iff,Real.norm_eq_abs] at mz
      exact mz.1
    linarith [neg_le_abs z.1,d.small]
  have radial : ∀ u ∈ Icc (0:ℝ) (2*π), 0 < 1 + (X u).1 → -(X u).1 < a := by
    intro u hu pu
    have g := d.radial pu (m u hu)
    change (X u).1^2 + (X u).2^2 < a^2 at g
    by_contra! h
    nlinarith [d.pos,sq_nonneg (X u).2]
  apply d.radial _ (m t ht)
  have h0 := radial 0 (left_mem_Icc.mpr two_pi_pos.le) p0
  by_contra! h
  have e : -a ∈ Icc (X t).1 (X 0).1 := ⟨by linarith [d.small],by linarith⟩
  have sub : Icc (0:ℝ) t ⊆ Icc (0:ℝ) (2*π) := Icc_subset_Icc_right ht.2
  obtain ⟨u,hu,eu⟩ := intermediate_value_Icc' ht.1 (ct.fst.mono sub) e
  change (X u).1 = -a at eu
  have f := radial u (sub hu) (by linarith [d.small])
  linarith

def turn (s : ℝ) := π * (1 - Real.cos (π*s))

theorem range_turn (s : ℝ) : turn s ∈ Icc (0:ℝ) (2*π) := by
  unfold turn
  exact ⟨mul_nonneg pi_pos.le (sub_nonneg.mpr (cos_le_one _)),by
    nlinarith [neg_one_le_cos (π*s),pi_pos]⟩

theorem first_turn : turn 0 = 0 := by simp [turn]
theorem last_turn : turn 1 = 2*π := by simp [turn]; ring

end BandAction

end Persist
end PlasmaLean.Circular.Construction.Flow
