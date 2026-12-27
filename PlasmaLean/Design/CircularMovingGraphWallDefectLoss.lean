/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphWallDefectIntegral

/-! # Second-order vacuum defect on the displaced shell -/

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

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (F : X →ₗ[ℝ] (Space → Space)) {L : Set Space} (t : X)
    {B H : Space → Space} {D Ω P : Set Space}

theorem weight_limit (cl : IsCompact L)
    (sm : ContDiff ℝ 2 (fun p : X × Space => F p.1 p.2))
    (fix : ∀ t x, x ∉ L → F t x = 0)
    {W : ℝ → ShellL2 D →L[ℝ] ShellL2 D}
    (h : ∀ᶠ r in 𝓝 (0:ℝ), FluxWeight F (r • t) D (W r)) :
    Tendsto W (𝓝 0) (𝓝 (ContinuousLinearMap.id ℝ _)) := by
  obtain ⟨J,T,e,d,k,_⟩ := weights F t D cl sm fix
  rw [← e]
  apply d.continuousAt.tendsto.congr'
  filter_upwards [h,k] with r hr kr
  exact ContinuousLinearMap.ext fun v => Lp.ext ((kr v).trans (hr v).symm)

theorem weighted_split {W : ShellL2 D →L[ℝ] ShellL2 D} (cp : IsCompact (closure D))
    (b : MemLp B 2 (volume.restrict D)) {u : ShellL2 D}
    (m : WeightedLeast D B W u) (h : FluxWeight F t D W) :
    ⟪W u,u⟫ = ⟪W (b.toLp B),b.toLp B⟫ - ⟪W (u-b.toLp B),u-b.toLp B⟫ := by
  have z := m.2.1 _ ((mem_iff cp _).mp ((same_iff cp b _).mp m.1))
  have x := h.symmetric F t D (u - b.toLp B) u
  rw [z] at x
  rw [inner_sub_right,sub_eq_zero] at z
  rw [map_sub,inner_sub_left,sub_eq_zero] at x
  rw [map_sub,inner_sub_right,inner_sub_left,inner_sub_left,← x,← z]
  ring

theorem projected_split (q : ShellL2 D) :
    ‖q‖^2 - ‖(invisibleSpace D).starProjection q‖^2 = ‖project D q‖^2 := by
  let z := (invisibleSpace D).starProjection q
  have orth : ⟪project D q,z⟫ = 0 := orthogonal q ((invisibleSpace D).starProjection_apply_mem _)
  have a := norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero _ _ orth
  rw [show project D q + z = q from sub_add_cancel q z] at a
  simpa only [sq] using sub_eq_of_eq_add a

/-- Eliminate the vacuum response by subtracting its weighted square from the
frozen competitor. No continuation across either interface is used. -/
theorem wall_loss (cl : IsCompact L)
    (sm : ContDiff ℝ 2 (fun p : X × Space => F p.1 p.2))
    (fix : ∀ t x, x ∉ L → F t x = 0)
    (cp : IsCompact (closure D)) (md : MeasurableSet D)
    (vac : VacuumField Ω H) (sub : closure D ⊆ Ω)
    (a : HarmonicSide P) (ext : D ⊆ P) (closed : closure (interior P) = P) :
    let B := H + a.Y
    ∃ (b : MemLp B 2 (volume.restrict D))
      (q : MemLp (frozen (F t) B) 2 (volume.restrict D))
      (W : ℝ → ShellL2 D →L[ℝ] ShellL2 D) (u : ℝ → ShellL2 D),
      W 0 = ContinuousLinearMap.id ℝ _ ∧ u 0 = b.toLp B ∧
      (∀ᶠ r in 𝓝 (0:ℝ), FluxWeight F (r • t) D (W r) ∧ WeightedLeast D B (W r) (u r) ∧
        ⟪W r (u r),u r⟫ = ⟪W r (b.toLp B),b.toLp B⟫ -
          ⟪W r (u r-b.toLp B),u r-b.toLp B⟫) ∧
      Tendsto (fun r => ⟪W r (u r-b.toLp B),u r-b.toLp B⟫ / r^2) (𝓝[≠] 0)
        (𝓝 (‖(invisibleSpace D).starProjection (q.toLp _)‖^2)) ∧
      ‖q.toLp _‖^2 - ‖(invisibleSpace D).starProjection (q.toLp _)‖^2 = ‖project D (q.toLp _)‖^2 := by
  intro B
  obtain ⟨b,q,W,u,e,h,w,d,_⟩ := wall_weight F t cl sm fix cp md vac sub a ext closed
  refine ⟨b,q,W,u,e,h,?_,?_,projected_split _⟩
  · exact w.mono fun r hr => ⟨hr.1,hr.2,weighted_split F (r • t) cp b hr.2 hr.1⟩
  have lim := weight_limit F t cl sm fix (w.mono fun _ hr => hr.1)
  simpa only [norm_neg] using squared_limit lim (show u 0 - b.toLp B = 0 from sub_eq_zero.mpr h)
    (d.sub_const (b.toLp B))

end WallVacuum

end Persist.GraphMetric
end PlasmaLean.Circular.Construction.Flow
