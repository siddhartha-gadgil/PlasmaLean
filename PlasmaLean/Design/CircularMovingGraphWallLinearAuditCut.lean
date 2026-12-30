/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphWallLinearAuditCone

/-! # Interior cutoffs converging to one with controlled field derivative -/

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

theorem Collar.tangent (c : Collar D B d) (s : WallPath.Side D B) :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ x ∈ closure D, ‖fderiv ℝ d x (B x)‖ ≤ L * |d x| := by
  let P (z : ℝ × Space) := ‖fderiv ℝ d z.2 (B z.2)‖ ≤ z.1 * |d z.2|
  have local_bound (x : Space) (h : x ∈ closure D) :
      ∃ L : ℝ, ∀ᶠ y in 𝓝 x, P (L,y) := by
    by_cases m : x ∈ interior D
    · let f (y : Space) := ‖fderiv ℝ d y (B y)‖
      let K := f x / |d x| + 1
      obtain ⟨Ω,o,b,r⟩ := s.ext
      have t := (r.contDiffAt (o.mem_nhds (b h))).continuousAt
      have cf : ContinuousAt f x :=
        ((c.smooth.continuous_fderiv (by norm_num)).continuousAt.clm_apply t).norm
      have p : 0 < |d x| := abs_pos.mpr (c.positive x m).ne'
      have u : f x < K * |d x| := by
        rw [← div_lt_iff₀ p]
        exact lt_add_one _
      exact ⟨K,(cf.eventually_lt (continuousAt_const.mul c.smooth.continuous.continuousAt.abs)
        u).mono fun _ e => e.le⟩
    obtain ⟨L,_,t⟩ := (c.edge x ⟨h,m⟩).tangent
    exact ⟨L,t⟩
  have t : ∀ᶠ z in (atTop : Filter ℝ) ×ˢ 𝓝ˢ (closure D), P z := by
    apply s.cp.mem_prod_nhdsSet_of_forall
    intro x hx
    obtain ⟨L,u⟩ := local_bound x hx
    exact eventually_prod_iff.mpr ⟨_,eventually_ge_atTop L,_,u,
      fun {_} h {_} b => b.trans (mul_le_mul_of_nonneg_right h (abs_nonneg _))⟩
  obtain ⟨L,b,h⟩ := ((eventually_ge_atTop 0).and t.curry).exists
  exact ⟨L,b,h.self_of_nhdsSet⟩

def window : ContDiffBump (0:ℝ) := ⟨1/2,1,by norm_num,by norm_num⟩

def cut (D : Set Space) (d : Space → ℝ) (n : ℕ) (x : Space) : ℝ := by
  classical
  exact if x ∈ interior D then 1 - window ((n:ℝ)*d x) else 0

theorem cut_inside {x : Space} (h : x ∈ interior D) (d : Space → ℝ) (n : ℕ) :
    cut D d n =ᶠ[𝓝 x] (fun y => 1 - window ((n:ℝ)*d y)) := by
  filter_upwards [isOpen_interior.mem_nhds h] with y hy
  simp [cut,hy]

theorem cut_zero (c : Collar D B d) {x : Space} (h : x ∉ interior D) (n : ℕ) :
    cut D d n =ᶠ[𝓝 x] (fun _ => 0) := by
  by_cases a : x ∈ closure D
  · have t : Tendsto (fun y => (n:ℝ)*d y) (𝓝 x) (𝓝 0) := by
      simpa only [Pi.mul_apply,(c.edge x ⟨a,h⟩).zero,mul_zero] using!
        (continuous_const.mul c.smooth.continuous : Continuous (fun y => (n:ℝ)*d y)).tendsto x
    filter_upwards [window.eventuallyEq_one.comp_tendsto t] with y hy
    simp [cut,show (window ((n:ℝ)*d y) : ℝ) = 1 from hy]
  filter_upwards [isClosed_closure.isOpen_compl.mem_nhds a] with y hy
  have n : y ∉ interior D := fun k => hy (subset_closure (interior_subset k))
  simp [cut,n]

theorem cut_smooth (c : Collar D B d) (n : ℕ) : ContDiff ℝ 1 (cut D d n) := by
  have w : ContDiff ℝ 1 window := window.contDiff
  apply contDiff_iff_contDiffAt.mpr
  intro x
  by_cases h : x ∈ interior D
  · exact (contDiff_const.sub (w.comp (contDiff_const.mul
      (c.smooth.of_le (by norm_num))))).contDiffAt.congr_of_eventuallyEq (cut_inside h d n)
  exact contDiffAt_const.congr_of_eventuallyEq (cut_zero c h n)

theorem cut_support (c : Collar D B d) (n : ℕ) : tsupport (cut D d n) ⊆ interior D :=
  fun _ h => by_contra fun m => (notMem_tsupport_iff_eventuallyEq.mpr (cut_zero c m n)) h

theorem cut_bound (D : Set Space) (d : Space → ℝ) (n : ℕ) (x : Space) :
    ‖cut D d n x‖ ≤ 1 := by
  by_cases a : x ∈ interior D
  · simp only [cut,ite_eq_left a,Real.norm_eq_abs]
    exact abs_le.mpr ⟨by linarith [window.le_one (x:=(n:ℝ)*d x)],
      sub_le_self _ window.nonneg⟩
  simp [cut,a]

theorem cut_eventually (c : Collar D B d) {x : Space} (h : x ∈ interior D) :
    ∀ᶠ n : ℕ in atTop, cut D d n =ᶠ[𝓝 x] (fun _ => 1) := by
  have t : Tendsto (fun n : ℕ => (n:ℝ)*d x) atTop atTop :=
    tendsto_natCast_atTop_atTop.atTop_mul_const (c.positive x h)
  filter_upwards [t.eventually (eventually_gt_atTop 1)] with n hn
  have g : Continuous (fun y => (n:ℝ)*d y) := continuous_const.mul c.smooth.continuous
  filter_upwards [cut_inside h d n,g.continuousAt.eventually (lt_mem_nhds hn)] with y e u
  have m : window.rOut ≤ dist ((n:ℝ)*d y) 0 := by
    rw [Real.dist_eq,sub_zero]
    exact u.le.trans (le_abs_self _)
  rw [e,window.zero_of_le_dist m,sub_zero]

end Audit
end WallLinear
end Persist.GraphMetric
end PlasmaLean.Circular.Construction.Flow
