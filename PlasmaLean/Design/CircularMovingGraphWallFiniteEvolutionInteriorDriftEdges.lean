/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphWallFiniteEvolutionInteriorDriftMatch

/-! # A common interval for the two rigid edges of a smooth layer -/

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

namespace Drift

open Hyperbolic Interior

variable {φ : Space → ℝ} {Ω K S : Set Space} {B : Space → Space} {μ p ρ γ : ℝ}
    {c x : Space} {t T τ : ℝ} {u : ℝ → Profile MHD.Index} {χ : Space → ℝ}

def buffer (φ : Space → ℝ) := {x | φ x ∈ Icc (1/10) (9/10)}

theorem in_buffer (hx : x ∈ band φ (1/8) (7/8)) : x ∈ buffer φ :=
  ⟨le_trans (by norm_num : (1:ℝ)/10 ≤ 1/8) hx.1.le,
    le_trans hx.2.le (by norm_num : (7:ℝ)/8 ≤ 9/10)⟩

theorem low_sub (φ : Space → ℝ) : band φ (1/8) (1/4) ⊆ band φ (1/8) (7/8) :=
  fun _ hx => ⟨hx.1,lt_trans hx.2 (by norm_num : (1:ℝ)/4 < 7/8)⟩

theorem high_sub (φ : Space → ℝ) : band φ (3/4) (7/8) ⊆ band φ (1/8) (7/8) :=
  fun _ hx => ⟨lt_trans (by norm_num : (1:ℝ)/8 < 3/4) hx.1,hx.2⟩

structure Edges (φ : Space → ℝ) (c : Space) (Ω : Set Space) (B : Space → Space)
    (u : ℝ → Profile MHD.Index) (I : Set ℝ) : Prop where
  low : ∀ t ∈ I, ∀ x ∈ band φ (1/8) (1/4), u t x = slide 0 B t x ∧ x - t • (0:Space) ∈ Ω
  high : ∀ t ∈ I, ∀ x ∈ band φ (3/4) (7/8), u t x = slide c B t x ∧ x - t • c ∈ Ω
  range : ∀ t ∈ I, ∀ x ∈ band φ (1/8) (7/8), |u t x MHD.den| ≤ 1/4

theorem edges (gas : MHD.Gas μ p ρ γ) (a : ContDiff ℝ ∞ χ) (b : HasCompactSupport χ)
    (h : ContDiff ℝ ∞ φ) (ks : HasCompactSupport φ) (e : ∀ x ∈ buffer φ, χ x = 1)
    (o : IsOpen Ω) (s : Side Ω B) (inc : buffer φ ⊆ Ω) (ht : 0 < T)
    (sol : Solves (MHD.matrix μ p ρ γ χ) (data χ φ c B) T u) :
    ∃ τ ∈ Ioo 0 T, Edges φ c Ω B u (Icc (-τ) τ) := by
  have k : IsCompact (buffer φ) := band_compact h ks (by norm_num) _
  obtain ⟨r,pr,hr⟩ := plateau gas a b k e o s inc
    (band_compact h ks (by norm_num : (0:ℝ) < 1/8) (1/4))
    (band_open h (1/10) (1/3))
    (fun x hx => ⟨lt_of_lt_of_le (by norm_num) hx.1,lt_of_le_of_lt hx.2 (by norm_num)⟩)
    (fun x hx => ⟨hx.1.le,le_trans hx.2.le (by norm_num : (1:ℝ)/3 ≤ 9/10)⟩)
    (fun x hx => ramp_low hx.2 c) ht sol
  obtain ⟨l,pl,hl⟩ := plateau gas a b k e o s inc
    (band_compact h ks (by norm_num : (0:ℝ) < 3/4) (7/8))
    (band_open h (2/3) (9/10))
    (fun x hx => ⟨lt_of_lt_of_le (by norm_num) hx.1,lt_of_le_of_lt hx.2 (by norm_num)⟩)
    (fun x hx => ⟨le_trans (by norm_num : (1:ℝ)/10 ≤ 2/3) hx.1.le,hx.2.le⟩)
    (fun x hx => ramp_high hx.1 c) ht sol
  let D := {z : ℝ × Space | |u z.1 z.2 MHD.den| < 1/4}
  have m (x) (hx : x ∈ buffer φ) : D ∈ 𝓝 (0,x) := by
    have d := (sol.smooth 0 (by simpa) x).continuousAt
    have j : |u 0 x MHD.den| < 1/4 := by
      rw [sol.initial,data_eq (e _ hx)]
      norm_num [MHD.den,MHD.pack]
    exact (continuousAt_pi.mp d MHD.den).abs (gt_mem_nhds j)
  obtain ⟨q,pq,hq⟩ := window k m
  let τ := min r (min l q)
  have z : τ ≤ min l q := min_le_right _ _
  refine ⟨τ,⟨lt_min pr.1 (lt_min pl.1 pq),(min_le_left _ _).trans_lt pr.2⟩,?_,?_,?_⟩
  · exact fun t h => fun x hx => hr t (subtime (min_le_left _ _) h) x (Ioo_subset_Icc_self hx)
  · exact fun t h x hx => hl t (subtime (z.trans (min_le_left _ _)) h) x (Ioo_subset_Icc_self hx)
  intro t ht x hx
  exact le_of_lt (show (t,x) ∈ D from
    hq ⟨subtime (z.trans (min_le_right _ _)) ht,in_buffer hx⟩)

end Drift

end Evolution

end WallPath.Nonlinear
end Persist.GraphMetric
end PlasmaLean.Circular.Construction.Flow
