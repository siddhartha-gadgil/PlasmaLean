/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelColumnHarmonicDrift
public import PlasmaLean.Design.CircularMovingGraphRelColumnWeightIntegral

/-! # Compact annular cutoffs with arbitrary normal extent -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Column.Change
open Fields MeasureTheory Set Filter Topology Real Metric Planar
open scoped RealInnerProductSpace ContDiff NNReal Convolution
open Rel.Kernel

namespace Radial
open Change.Harmonic
open AngleTest

def cutoff : ContDiffBump (0:ℝ) := ⟨1,2,one_pos,one_lt_two⟩

def scaled (s t : ℝ) := cutoff (t/s)

variable {s t P Z h : ℝ}

theorem smooth (s : ℝ) : ContDiff ℝ ∞ (scaled s) :=
  cutoff.contDiff.comp (contDiff_id.div_const s)

theorem one (p : 0 < s) (k : |t| ≤ s) : scaled s t = 1 := by
  apply cutoff.one_of_mem_closedBall
  simpa only [mem_closedBall,dist_zero_right,Real.norm_eq_abs,abs_div,abs_of_pos p,
    cutoff,div_le_one p] using k

theorem zero (p : 0 < s) (k : 2*s ≤ |t|) : scaled s t = 0 := by
  apply cutoff.zero_of_le_dist
  simpa only [dist_zero_right,Real.norm_eq_abs,abs_div,abs_of_pos p,cutoff,le_div_iff₀ p] using k

theorem range_scaled (s t : ℝ) : scaled s t ∈ Icc (0:ℝ) 1 :=
  ⟨cutoff.nonneg,cutoff.le_one⟩

theorem bound : ∃ C : ℝ, 0 ≤ C ∧ ∀ s : ℝ, 0 < s → ∀ t, |deriv (scaled s) t| ≤ C/s := by
  obtain ⟨C,c⟩ := (cutoff.hasCompactSupport.fderiv ℝ).exists_bound_of_continuous
    (cutoff.contDiff (n:=⊤) |>.continuous_fderiv (by simp))
  refine ⟨C,(norm_nonneg _).trans (c 0),fun s ps t => ?_⟩
  have l := ((cutoff.contDiff (n:=⊤)).differentiable (by simp) (t/s)).hasDerivAt.comp t
    ((hasDerivAt_id' t).div_const s)
  change |deriv (⇑cutoff ∘ fun x => x/s) t| ≤ _
  rw [l.deriv,← div_eq_mul_one_div,abs_div,abs_of_pos ps]
  apply div_le_div_of_nonneg_right _ ps.le
  rw [← Real.norm_eq_abs,deriv]
  exact ((fderiv ℝ (⇑cutoff) (t/s)).le_of_opNorm_le (c _) 1).trans (by simp)

def rad (s : ℝ) (y : Y) := scaled s ‖y.2‖
def line (s : ℝ) (y : Y) := scaled s y.1

theorem near (p : 0 < s) {y : Y} (k : ‖y.2‖ < s) :
    rad s =ᶠ[𝓝 y] fun _ => 1 := by
  filter_upwards [continuous_snd.norm.continuousAt.eventually (gt_mem_nhds k)] with x hx
  exact one p (by rw [abs_norm]; exact le_of_lt hx)

theorem far (p : 0 < s) {y : Y} (k : 2*s < ‖y.2‖) :
    rad s =ᶠ[𝓝 y] fun _ => 0 := by
  filter_upwards [continuous_snd.norm.continuousAt.eventually (lt_mem_nhds k)] with x hx
  exact zero p (by rw [abs_norm]; exact le_of_lt hx)

theorem rad_smooth (p : 0 < s) : ContDiff ℝ ∞ (rad s) := by
  rw [contDiff_iff_contDiffAt]
  intro y
  by_cases m : y.2 = 0
  · exact (contDiffAt_const (c:=(1:ℝ))).congr_of_eventuallyEq (near p (by simpa [m] using p))
  exact (smooth s).contDiffAt.comp y (contDiffAt_snd.norm ℝ m)

theorem line_smooth (s : ℝ) : ContDiff ℝ ∞ (line s) :=
  (smooth s).comp contDiff_fst

def ringCut (Z P h : ℝ) (y : Y) := line Z y * rad P y * (1 - rad h y)

theorem unit (z : 0 < Z) (p : 0 < P) (l : 0 < h) (y : Y)
    (j : |y.1| ≤ Z) (a : 2*h ≤ ‖y.2‖) (b : ‖y.2‖ ≤ P) :
    ringCut Z P h y = 1 := by
  simp [ringCut,line,rad,one z j,one p (by rwa [abs_norm] : |‖y.2‖| ≤ P),
    zero l (by rwa [abs_norm] : 2*h ≤ |‖y.2‖|)]

theorem unit_bound (Z P h : ℝ) (y : Y) : ringCut Z P h y ∈ Icc (0:ℝ) 1 := by
  have i : line Z y ∈ Icc (0:ℝ) 1 := range_scaled _ _
  have j : rad P y ∈ Icc (0:ℝ) 1 := range_scaled _ _
  have k : rad h y ∈ Icc (0:ℝ) 1 := range_scaled _ _
  have m := mul_nonneg i.1 j.1
  exact ⟨mul_nonneg m (sub_nonneg.mpr k.2), (mul_le_of_le_one_right m (sub_le_self _ k.1)).trans
    ((mul_le_of_le_one_right i.1 j.2).trans i.2)⟩

theorem annulus (z : 0 < Z) (p : 0 < P) (l : 0 < h) :
    Annulus h (2*P) (ringCut Z P h) := by
  refine ⟨l,by positivity,((line_smooth Z).mul (rad_smooth p)).mul
    (contDiff_const.sub (rad_smooth l)),?_,?_,fun y => (unit_bound _ _ _ y).1,?_,?_⟩
  · refine HasCompactSupport.of_support_subset_isCompact
      ((isCompact_closedBall (0:ℝ) (2*Z)).prod (isCompact_closedBall (0:Space) (2*P))) ?_
    intro y hy
    change ringCut Z P h y ≠ 0 at hy
    simp only [mem_prod,mem_closedBall,dist_zero_right,Real.norm_eq_abs]
    constructor
    · by_contra! k
      exact hy (by simp [ringCut,line,zero z k.le])
    by_contra! k
    exact hy (by simp [ringCut,(far p k).eq_of_nhds])
  · intro v x y e
    simp [ringCut,rad,line,e]
  · intro y hy
    simp [ringCut,(near l hy).eq_of_nhds]
  · intro y hy
    simp [ringCut,(far p hy).eq_of_nhds]

end Radial
end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Column.Change
