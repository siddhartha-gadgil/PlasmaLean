/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphWallFiniteEvolutionDriftUniformClock

/-! # A uniform material realization of bounded shell solutions -/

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

/-- Eulerian and material fields agree throughout a region larger
than the changing part of the shell. -/
structure Realization (φ : Space → ℝ) (c : Space) (I : Set ℝ) (B : Space → Space)
    (P : ℝ → Space ≃ₜ Space) (N : ℝ → Space → ℝ) (U G : ℝ → Space → Space) : Prop where
  start : P 0 = Homeomorph.refl _
  slice : ∀ t ∈ I, Slice φ c P t
  velocity : ∀ t ∈ I, ∀ x, Material.velocity P t x = joined φ c U t (P t x)
  density : ∀ t ∈ I, EqOn (Nonlinear.density (P t)) (N t) (testing φ)
  magnetic : ∀ t ∈ I, EqOn (pushField (P t) B) (G t) (testing φ)

/-- A speed bound is sufficient to choose the common physical interval. -/
theorem uniform_flow (d : Cut φ D E) (o : 0 < T) {L : ℝ} (pL : 0 < L) :
    ∃ τ ∈ Ioc 0 (T/2), ∀ {c : Space} {N : ℝ → Space → ℝ} {U G : ℝ → Space → Space},
      Layer φ c (Icc (-T) T) B μ p ρ γ N U G → ‖c‖ ≤ L →
      (∀ t ∈ Icc (-T) T, ∀ x ∈ band φ (1/8) (7/8), ‖U t x‖ ≤ L) →
      ∃ P : ℝ → Space ≃ₜ Space, Realization φ c (Icc 0 τ) B P N U G ∧
        ∀ t ∈ Icc 0 τ, Balance (testing φ) B P μ p ρ γ t := by
  obtain ⟨τ,w,fixed⟩ := d.clock (half_pos o) pL
  refine ⟨τ,w,?_⟩
  intro c N U G h lc b
  obtain ⟨_,P,a,f⟩ := (h.local_velocity d o).flow isCompact_Icc
  have j := Icc_subset_Icc_right (b := 0) w.2
  have l := h.restrict (Icc_subset_Icc (by linarith : -T ≤ 0)
    (show τ ≤ T from w.2.trans (half_lt_self o).le))
  have z : (0:ℝ) ∈ Icc 0 τ := left_mem_Icc.mpr w.1.le
  have g (s) (hs : s ∈ Icc 0 τ) (x : Space) := f s (j hs) x (mem_univ _)
  have e := fixed a.regular a.start (fun s hs x => by
    rw [g s hs]
    exact joined_le lc (b s ⟨by linarith [hs.1],by linarith [hs.2,w.2]⟩) _)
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
  refine ⟨P,⟨a.start,r,g,?_,?_⟩,fun _ ht => balance d y l.laws q z k ht r⟩
  · intro t ht x hx
    exact (y.density_eq l.laws ht (stay r ht hx) q z).symm
  intro t ht x hx
  exact (y.magnetic_eq l.laws ht (stay r ht hx) q z).symm

end Drift

end Evolution
end Nonlinear
end WallPath
end GraphMetric
end Persist
end PlasmaLean.Circular.Construction.Flow
