/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphWallFiniteEvolutionHomologyBound

/-! # A common material flow interval for bounded homologous rates -/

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

theorem stay (z : ∀ r ∈ I, Slice φ k P r) (ht : t ∈ I)
    (hx : x ∈ Drift.band φ (5/32) (27/32)) (r : ℝ) (hr : r ∈ I) :
    P r ((P t).symm x) ∈ Drift.band φ (1/8) (7/8) := by
  have a := (z _ ht).close ((P t).symm x)
  rw [(P t).apply_symm_apply] at a
  obtain ⟨a₁,a₂⟩ := abs_lt.mp a
  obtain ⟨b₁,b₂⟩ := abs_lt.mp ((z _ hr).close ((P t).symm x))
  exact ⟨by linarith only [hx.1,a₂,b₁], by linarith only [hx.2,a₁,b₂]⟩

theorem balance (a : Cut φ D E) (h : Track (Drift.band φ (1/8) (7/8)) P I U)
    (s : System (Drift.band φ (1/8) (7/8)) I B μ p ρ γ N U G)
    (q : Convex ℝ I) (h0 : 0 ∈ I) (d : UniqueDiffOn ℝ I) (ht : t ∈ I)
    (z : ∀ r ∈ I, Slice φ k P r) :
    Balance (Drift.band φ (5/32) (27/32)) B P μ p ρ γ t :=
  (h.force_law s q h0 d ht (fun _ hx => stay z ht hx)).balance
    (a.open_band _ _) (a.compact_band (by norm_num) _)

variable {C : ℝ}

/-- The material time is chosen before the rate or the member of
the Eulerian family. -/
theorem uniform_flow (d : Cut φ D E) (o : 0 < T) (pL : 0 < L) (pC : 0 < C) :
    ∃ τ ∈ Ioc 0 (T/2), ∀ k ∈ Icc (-L) L, ∀ {Z : ℝ → Profile MHD.Index},
      Layer φ k (Icc (-T) T) B μ p ρ γ (MHD.N Z) (MHD.U Z) (MHD.G Z) →
      EqOn (MHD.U Z 0) (ramp φ k) (Drift.band φ (1/8) (7/8)) →
      (∀ t ∈ Icc (-T) T, ∀ x ∈ Drift.band φ (1/8) (7/8), ‖MHD.U Z t x‖ ≤ C) →
      ∃ P : ℝ → Space ≃ₜ Space, Run φ k (Icc 0 τ) B P Z ∧
        ∀ t ∈ Icc 0 τ, Balance (testing φ) B P μ p ρ γ t := by
  obtain ⟨R,_,radius⟩ := bounded_support d.compact
  have u := lt_min (half_pos o) (show 0 < 1/(2*L) by positivity)
  obtain ⟨τ,l,fixed⟩ := d.clock u (show 0 < max C (2*L*R) from lt_max_of_lt_left pC)
  obtain ⟨w,m⟩ := le_min_iff.mp l.2
  refine ⟨τ,⟨l.1,w⟩,?_⟩
  intro k hk Z h init b
  obtain ⟨_,P,patch,f⟩ := (h.local_velocity d o).flow isCompact_Icc
  have j := Icc_subset_Icc_right (b := 0) w
  have inc := Icc_subset_Icc (by linarith : -T ≤ 0) (show τ ≤ T from w.trans (half_lt_self o).le)
  have laws := h.restrict inc
  have z : (0:ℝ) ∈ Icc 0 τ := left_mem_Icc.mpr l.1.le
  have g (s) (hs : s ∈ Icc 0 τ) (x : Space) := f s (j hs) x (mem_univ _)
  have bound (s) (hs : s ∈ Icc 0 τ) := (scale_bound pL hk (Icc_subset_Icc_right m hs)).2
  have e := fixed patch.regular patch.start (fun s hs x => by
    rw [g _ hs]
    exact joined_bound radius (bound s hs) (abs_le.mpr hk) pC.le (b s (inc hs)) _)
  have y : Track (Drift.band φ (1/8) (7/8)) P (Icc 0 τ) (MHD.U Z) := by
    refine ⟨d.open_band _ _,patch.regular,patch.start,fun _ ht => patch.positive (j ht),?_⟩
    intro t ht x hx
    exact (f.spatial patch (j ht) (mem_univ x)).trans (joined_eq hx)
  have q := convex_Icc (𝕜 := ℝ) 0 τ
  have v := uniqueDiffOn_Icc l.1
  have r (t) (ht : t ∈ Icc 0 τ) : Slice φ k P t := by
    refine ⟨patch.regular,patch.positive (j ht),laws.positive t ht,e t ht,?_,?_⟩
    · intro x hx
      have u (s) (hs : s ∈ Icc 0 τ) : Material.velocity P s x = 0 := by
        rw [g _ hs]
        exact laws.zero hs (by linarith only [hx,(abs_lt.mp (e s hs x)).2])
      simpa only [smul_zero,add_zero] using rigid patch.regular patch.start q z v ht u
    intro x hx
    refine radial_particle patch.regular patch.start q z laws.positive ?_ v ht
    intro s hs
    rw [g _ hs]
    exact laws.expand hs (by linarith only [hx,(abs_lt.mp (e s hs x)).1])
  refine ⟨P,⟨patch.start,?_,r,bound,g,?_,?_⟩,fun _ ht => balance d y laws.laws q z v ht r⟩
  · funext x
    rw [g 0 z,patch.start,Homeomorph.refl_apply,id_eq,joined_launch init]
  · intro t ht x hx
    exact (y.density_eq laws.laws ht (stay r ht hx) q z).symm
  intro t ht x hx
  exact (y.magnetic_eq laws.laws ht (stay r ht hx) q z).symm

end Homology

end Evolution

end WallPath.Nonlinear
end Persist.GraphMetric
end PlasmaLean.Circular.Construction.Flow
