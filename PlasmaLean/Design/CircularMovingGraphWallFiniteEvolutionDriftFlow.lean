/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphWallFiniteEvolutionDriftClock

/-! # Material flow of the joined shell solution -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow
open Set Filter Topology Fields MeasureTheory Real
open PolynomialField Vacuum Design.RationalStellarator Real Rotation
open Harmonic Axis Control Forms Contract CircleEquation
open PlasmaLean.Circular.CoilControl.Newton

namespace Persist
open Metric

open PhaseData
open CoilControl CoilControl.SmoothBoundary
open Fields.QSRank
open scoped RealInnerProductSpace
namespace GraphMetric

open CurvedFace Frequency
open scoped ContDiff

namespace WallPath
namespace Nonlinear

namespace Evolution

open Material WallVacuum

namespace Drift
open Interior

variable {Ω D E : Set Space} {P : ℝ → Space ≃ₜ Space} {I : Set ℝ}
    {μ p ρ γ t : ℝ} {B : Space → Space} {x : Space}
    {N : ℝ → Space → ℝ} {U G : ℝ → Space → Space}

variable {φ : Space → ℝ} {c : Space} {T : ℝ}

theorem Layer.restrict (h : Layer φ c I B μ p ρ γ N U G) {R : Set ℝ} (e : R ⊆ I) :
    Layer φ c R B μ p ρ γ N U G := by
  have a := h.laws
  exact ⟨⟨a.initial,fun _ t => a.dn _ (e t),fun _ t => a.du _ (e t),
    fun _ t => a.dg _ (e t),fun _ t => a.pressure _ (e t),fun _ t => a.flux _ (e t),
    fun _ t => a.div _ (e t),fun _ t => a.mass _ (e t),fun _ t => a.induction _ (e t),
    fun _ t => a.momentum _ (e t)⟩,fun _ t => h.smooth _ (e t),
    fun _ t => h.low _ (e t),fun _ t => h.high _ (e t)⟩

theorem joined_launch
    (a : ∀ x ∈ band φ (1/8) (7/8), U 0 x = Real.smoothTransition (3*φ x-1) • c)
    (x : Space) : joined φ c U 0 x = Real.smoothTransition (3*φ x-1) • c := by
  unfold joined
  split
  · rw [Real.smoothTransition.zero_of_nonpos (by linarith),zero_smul]
  split
  · rw [Real.smoothTransition.one_of_one_le (by linarith),one_smul]
  exact a x ⟨by linarith,by linarith⟩

/-- One homeomorphism path and the spatial momentum test in the
transition region, before using either pressure jump. -/
theorem Layer.flow (h : Layer φ c (Icc (-T) T) B μ p ρ γ N U G)
    (d : Cut φ D E) (o : 0 < T) :
    ∃ τ > (0:ℝ), ∃ P : ℝ → Space ≃ₜ Space, P 0 = Homeomorph.refl _ ∧
      (∀ x, Material.velocity P 0 x = joined φ c U 0 x) ∧
      ∀ t ∈ Icc 0 τ, Slice φ c P t ∧ Balance (band φ (5/32) (27/32)) B P μ p ρ γ t := by
  obtain ⟨_,P,a,f⟩ := (h.local_velocity d o).flow isCompact_Icc
  obtain ⟨τ,w,e⟩ := interval a d.smooth.continuous (half_pos o)
  have j := Icc_subset_Icc_right (b := 0) w.2
  have l := h.restrict (Icc_subset_Icc (by linarith : -T ≤ 0)
    (show τ ≤ T from w.2.trans (half_lt_self o).le))
  have z : (0:ℝ) ∈ Icc 0 τ := left_mem_Icc.mpr w.1.le
  have g (s) (hs : s ∈ Icc 0 τ) (x : Space) := f s (j hs) x (mem_univ _)
  have y : Track (band φ (1/8) (7/8)) P (Icc 0 τ) U := by
    refine ⟨d.open_band _ _,a.regular,a.start,fun _ ht => a.positive (j ht),?_⟩
    intro t ht x hx
    exact (f.spatial a (j ht) (mem_univ x)).trans (joined_eq hx)
  have q := convex_Icc (𝕜 := ℝ) 0 τ
  have k := uniqueDiffOn_Icc w.1
  have r (t) (ht : t ∈ Icc 0 τ) : Slice φ c P t := by
    refine ⟨a.regular,a.positive (j ht),e t ht,?_,?_⟩
    · intro x hx
      have u (s) (hs : s ∈ Icc 0 τ) : Material.velocity P s x = 0 := by
        rw [g _ hs]
        exact l.zero hs (by linarith only [hx,(abs_lt.mp (e s hs x)).2])
      simpa only [smul_zero,add_zero] using rigid a.regular a.start q z k ht u
    intro x hx
    refine rigid a.regular a.start q z k ht ?_
    intro s hs
    rw [g _ hs]
    exact l.translate hs (by linarith only [hx,(abs_lt.mp (e s hs x)).1])
  refine ⟨τ,w.1,P,a.start,?_,fun t ht => ⟨r t ht,balance d y l.laws q z k ht r⟩⟩
  intro x
  simpa only [a.start,Homeomorph.refl_apply,id_eq] using g 0 z x

end Drift

end Evolution
end Nonlinear
end WallPath
end GraphMetric
end Persist
end PlasmaLean.Circular.Construction.Flow
