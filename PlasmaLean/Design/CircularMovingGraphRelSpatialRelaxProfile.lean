/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialRelaxAmperes
public import PlasmaLean.Design.CircularMovingGraphRelSpatialConductionSection

/-! # A nonzero family of section averages with common control -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
open Bath.Burn Bath.Burn.Rel Rel.Mild CoilControl
open Rel.Kernel.Local.Reaction (Parameters)
open Rel.Transfer (Sensors)
open Fields MeasureTheory Set Filter Topology Metric Flight Flight.Species
open Pulse Cuts PhaseData
open Burn.Operating hiding I Layer SpatialLedger SpatialErrors
open Spatial Stress Forms Contract Design.RationalStellarator PolynomialField
open Rel.Kernel Vacuum Bath.Burn.Retain MeteredRun
open scoped NNReal RealInnerProductSpace
open MaxwellGroup Column

open scoped ContDiff ENNReal
namespace Relaxation

open Conduction Fields.QSRank
variable {τ b ξ Λ h B : ℝ} {d : Device τ b} {f : ℝ → ℝ}

/-- An unsigned unit-mass detector reads a signed current.
Its dimensionless support is declared independently of the device scale. -/
structure Detector (h : ℝ) (f : ℝ → ℝ) : Prop where
  smooth : ContDiff ℝ ∞ f
  profile : Conduction.Profile h f
  pos : ∀ s, 0 ≤ f s
  mass : (∫ s, f s) = 1

theorem detector (p : 0 < h) : ∃ f, Detector h f := by
  let v : ContDiffBump (0:ℝ) := ⟨h/2,h,half_pos p,half_lt_self p⟩
  refine ⟨v.normed volume,v.contDiff_normed,⟨v.contDiff_normed,?_⟩,v.nonneg_normed,
    v.integral_normed⟩
  intro s hs
  by_contra e
  have m : s ∈ Function.support (v.normed volume) := e
  rw [v.support_normed_eq,Metric.mem_ball,Real.dist_eq,sub_zero] at m
  exact hs.not_gt m

theorem Detector.bounded (a : Detector h f) :
    ∃ B, 0 ≤ B ∧ ∀ Λ ≥ (1:ℝ), Band h B Λ f := by
  have k : HasCompactSupport f := by
    apply HasCompactSupport.intro (isCompact_closedBall (0:ℝ) h)
    intro s hs
    rw [mem_closedBall_zero_iff,Real.norm_eq_abs] at hs
    exact a.profile.support s (lt_of_not_ge hs).le
  obtain ⟨D,u⟩ := k.exists_bound_of_continuous a.smooth.continuous
  obtain ⟨K,l⟩ := (k.fderiv ℝ).exists_bound_of_continuous
    (a.smooth.continuous_fderiv (by simp))
  have p := (norm_nonneg _).trans ((u 0).trans (le_max_left D K))
  exact ⟨max D K,p,fun _ h => ⟨a.smooth,a.profile.support,
    fun s => (u s).trans (le_max_left _ _),fun s =>
      ((l s).trans (le_max_right _ _)).trans (le_mul_of_one_le_right p h)⟩⟩

theorem Band.enlarge (p : Band h B Λ f) (j : h ≤ ξ) : Band ξ B Λ f :=
  ⟨p.smooth,fun _ e => p.support _ (j.trans e),p.value,p.derivative⟩

theorem ready_smaller (k : Conduction.Ready d.v d.W h Λ) (e : ξ ≤ h) :
    Conduction.Ready d.v d.W ξ Λ := ⟨k.1,fun f b => k.2 f
      ⟨b.regular,fun _ l => b.support _ (e.trans l)⟩⟩

end Relaxation
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
