/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialConductionPlanarLaw

/-! # An offset-weighted weak estimate for the actual kinetic solution -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
open Bath.Burn Bath.Burn.Rel Rel.Mild
open Fields MeasureTheory Set Filter Topology Metric Flight Flight.Species Real
open scoped RealInnerProductSpace Interval
namespace Conduction.PlanarResponse
open Planar.Line Rel.Average Rel.Collision

open Planar Planar.Kinetic
open scoped ContDiff
open Rel.Kernel Rel.Kernel.Local Rel.Kernel.Local.Reaction Column Column.Change
open Column.Change.Kato
namespace Opening

variable {T e M P D Z L : ℝ} {d : Calibrated} {par : Parameters}
    {angle : Fin 6 → ℝ → ℝ} {H : ℝ → Space} {l r₀ : Seed (charges e)}
    {h C R U : ℝ} {z : ℝ × ℝ} {v : ℝ} {i : Fin 6}

variable (r : Realization T e M P D Z L d par angle H l r₀)
    {f : Space → ℝ} {α ε : ℝ}

def bias (i : Fin 6) (f : Space → ℝ) (h : ℝ) :=
  transported h i f (prior l r₀ Z i) - translated (linePhase r.b r.g) L h i f

/-- The signed discrepancy against a velocity test times the initial
normal offset gains a power of time over the absolute bound, despite
singular angular scattering and nonlinear feedback. -/
theorem weak_moment (a : Launch l L) (b : Launch r₀ L) (cap : L < R) (i : Fin 6)
    (c : ContDiff ℝ ∞ f) (k : HasCompactSupport f) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ h, 0 < h → 4*h ≤ T →
      Integrable (bias r i f h) (Front.region T R) ∧
      |∫ y, bias r i f h y ∂Front.region T R| ≤ K*h^3 := by
  obtain ⟨K,pK,hK⟩ := paired_law r i c k
  refine ⟨K*4*(32*(exp 1*exp 1)),by positivity,?_⟩
  intro h ph small
  obtain ⟨A,ia,eq,bd⟩ := hK h ph small
  have : SFinite (Planar.slab T) := by unfold Planar.slab; infer_instance
  have j := translated_int ph c.continuous r.solution.bounds.phase T R L i
  have y := prior_int l r₀ Z ph c.continuous T R i
  have it : Integrable (test h) (Planar.slab T) :=
    Line.Window.integrable (φ := fun s x => test h (s,x)) ⟨4*h,off ph⟩ (smooth h).continuous
  refine ⟨y.sub j,?_⟩
  rw [bias,integral_sub' y j,prior_eq a b i c.continuous ph small cap Z,← eq,abs_sub_comm]
  unfold Front.region at j ⊢
  rw [integral_prod _ j,← integral_sub j.integral_prod_left ia,← Real.norm_eq_abs]
  refine (norm_integral_le_of_norm_le ((it.const_mul (4*h)).const_mul K) ?_).trans ?_
  · filter_upwards [bd] with z hz
    rw [Real.norm_eq_abs,project r.solution.bounds.phase i h z cap c.continuous]
    exact hz
  rw [integral_const_mul,integral_const_mul]
  apply (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (integral_test ph T)
    (by positivity : 0 ≤ 4*h)) pK).trans
  exact le_of_eq (by ring)

theorem smooth_gap (a : Launch l L) (b : Launch r₀ L) (i : Fin 6) (pe : 0 < ε) :
    ∃ f : Space → ℝ, ContDiff ℝ ∞ f ∧ HasCompactSupport f ∧
      ∀ p, |f p - (r₀.val (i,p) - l.val (i,p))| ≤ ε := by
  obtain ⟨f,c,approx,sub⟩ :=
    Continuous.exists_contDiff_approx ⊤ ((b.smooth i).continuous.sub (a.smooth i).continuous)
      (ε := fun _ => ε) continuous_const (fun _ => pe)
  refine ⟨f,c,HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall 0 L)
    (sub.trans ?_),fun p => by simpa only [Pi.sub_apply,Real.dist_eq] using (approx p).le⟩
  intro p hp
  by_contra n
  have np := not_le.mp (mt mem_closedBall_zero_iff.mpr n)
  exact hp (by simp [a.cap i p np,b.cap i p np])

end Opening

end Conduction.PlanarResponse
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
