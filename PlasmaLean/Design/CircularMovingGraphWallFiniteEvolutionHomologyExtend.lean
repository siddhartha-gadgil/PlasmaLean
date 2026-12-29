/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphWallFiniteEvolutionHomologyData

/-! # A C² velocity across expanding and fixed collars -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow
open Set Filter Topology Fields MeasureTheory Real
open scoped Interval
open PolynomialField Vacuum Design.RationalStellarator Real Rotation
open Harmonic Axis Control Forms Contract CircleEquation
open PlasmaLean.Circular.CoilControl.Newton

namespace Persist.GraphMetric
open Metric PhaseData CoilControl CoilControl.SmoothBoundary
open Fields.QSRank
open scoped RealInnerProductSpace ContDiff
open CurvedFace Frequency
namespace WallPath.Nonlinear

namespace Evolution

open Material WallVacuum

namespace Homology

open Hyperbolic Interior

variable {D E W : Set Space} {P : ℝ → Space ≃ₜ Space} {I : Set ℝ}
    {μ p ρ γ t k T τ L : ℝ} {B : Space → Space} {x : Space}
    {N : ℝ → Space → ℝ} {U G : ℝ → Space → Space} {φ : Space → ℝ}

open Drift

theorem joined_eq (ht : x ∈ Drift.band φ (1/8) (7/8)) : joined φ k U t x = U t x := by
  simp only [joined,ite_eq_right ht.1.not_ge,ite_eq_right ht.2.not_ge]

namespace Layer

variable (h : Layer φ k I B μ p ρ γ N U G) (ht : t ∈ I)
include h ht

theorem zero (hx : φ x < 1/4) : joined φ k U t x = 0 := by
  by_cases a : φ x ≤ 1/8
  · exact ite_eq_left a
  rw [joined_eq (show x ∈ Drift.band φ (1/8) (7/8) from ⟨lt_of_not_ge a,by linarith⟩)]
  exact h.low t ht x ⟨lt_of_not_ge a,hx⟩

theorem expand (hx : 3/4 < φ x) : joined φ k U t x = radial k t x := by
  by_cases a : 7/8 ≤ φ x
  · simp only [joined,ite_eq_right (show ¬φ x ≤ 1/8 by linarith),ite_eq_left a]
  rw [joined_eq (show x ∈ Drift.band φ (1/8) (7/8) from ⟨by linarith,lt_of_not_ge a⟩)]
  exact h.high t ht x ⟨hx,lt_of_not_ge a⟩

omit ht in
theorem regular (d : Continuous φ) (hI : I ∈ 𝓝 t) (x : Space) :
    ContDiffAt ℝ 2 (Function.uncurry (joined φ k U)) (t,x) := by
  have e : Continuous (fun z : ℝ × Space => φ z.2) := d.comp continuous_snd
  have u : ∀ᶠ z : ℝ × Space in 𝓝 (t,x), z.1 ∈ I := continuousAt_fst hI
  by_cases a : φ x < 1/4
  · apply (contDiffAt_const (c := (0:Space))).congr_of_eventuallyEq
    filter_upwards [u,e.continuousAt.eventually (gt_mem_nhds a)] with z hz hy
    exact h.zero hz hy
  by_cases b : 3/4 < φ x
  · apply (radial_smooth (h.positive t (mem_of_mem_nhds hI)) x).congr_of_eventuallyEq
    filter_upwards [u,e.continuousAt.eventually (lt_mem_nhds b)] with z hz hy
    exact h.expand hz hy
  have m : φ x ∈ Ioo (1/8) (7/8) := ⟨by linarith,by linarith⟩
  apply (h.smooth t (mem_of_mem_nhds hI) _ m).congr_of_eventuallyEq
  filter_upwards [e.continuousAt.eventually (isOpen_Ioo.mem_nhds m)] with z hz
  exact joined_eq hz

end Layer

/-- The joined velocity is ambient C², has compact spatial support
independent of time and needs no data at either physical boundary. -/
theorem Layer.local_velocity (h : Layer φ k (Icc (-T) T) B μ p ρ γ N U G)
    (d : Cut φ D E) (o : 0 < T) :
    LocalVelocity univ (tsupport φ) (Icc 0 (T/2)) (joined φ k U) := by
  refine ⟨isOpen_univ,d.compact.isCompact,subset_univ _,?_,?_⟩
  · intro t ht x _
    exact h.regular d.smooth.continuous (Icc_mem_nhds (by linarith [ht.1])
      (by linarith [ht.2])) x
  intro t _ x _ hx
  exact ite_eq_left (by rw [image_eq_zero_of_notMem_tsupport hx]; norm_num)

theorem Layer.restrict (h : Layer φ k I B μ p ρ γ N U G) {R : Set ℝ} (e : R ⊆ I) :
    Layer φ k R B μ p ρ γ N U G := by
  have a := h.laws
  exact ⟨⟨a.initial,fun _ t => a.dn _ (e t),fun _ t => a.du _ (e t),
    fun _ t => a.dg _ (e t),fun _ t => a.pressure _ (e t),fun _ t => a.flux _ (e t),
    fun _ t => a.div _ (e t),fun _ t => a.mass _ (e t),fun _ t => a.induction _ (e t),
    fun _ t => a.momentum _ (e t)⟩,fun _ t => h.smooth _ (e t),
    fun _ t => h.low _ (e t),fun _ t => h.high _ (e t),fun _ t => h.positive _ (e t)⟩

theorem joined_launch (a : EqOn (U 0) (ramp φ k) (Drift.band φ (1/8) (7/8))) (x : Space) :
    joined φ k U 0 x = ramp φ k x := by
  unfold joined
  split
  · rw [ramp,Real.smoothTransition.zero_of_nonpos (by linarith),zero_smul]
  split
  · rw [ramp,Real.smoothTransition.one_of_one_le (by linarith),one_smul,radial,a_initial,
      div_one]
  exact a ⟨by linarith,by linarith⟩

end Homology

end Evolution

end WallPath.Nonlinear
end Persist.GraphMetric
end PlasmaLean.Circular.Construction.Flow
