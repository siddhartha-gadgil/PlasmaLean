/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphWallFiniteEvolutionInteriorDriftUniformPlateau

/-! # The same lifetime for both edges and the equilibrium reference -/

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

variable {L C : ℝ} {Z : Space → ℝ → Profile MHD.Index}

theorem uniform_edges (gas : MHD.Gas μ p ρ γ) (a : ContDiff ℝ ∞ χ) (b : HasCompactSupport χ)
    (h : ContDiff ℝ ∞ φ) (ks : HasCompactSupport φ) (e : ∀ x ∈ buffer φ, χ x = 1)
    (o : IsOpen Ω) (s : Side Ω B) (inc : buffer φ ⊆ Ω)
    (pL : 0 < L) (pt : 0 < T) (pc : 0 < C) :
    ∃ τ ∈ Ioo 0 T, ∀ {u : ℝ → Profile MHD.Index} {c : Space}, ‖c‖ ≤ L →
      Solves (MHD.matrix μ p ρ γ χ) (data χ φ c B) T u → UniformJets u T C →
      Edges φ c Ω B u (Icc (-τ) τ) ∧
        (c = 0 → ∀ t ∈ Icc (-τ) τ, EqOn (u t) (MHD.quiet B t) (band φ (1/8) (7/8))) := by
  have k : IsCompact (buffer φ) := band_compact h ks (by norm_num) _
  obtain ⟨r,pr,hr⟩ := uniform_plateau (φ := φ) gas a b k e o s inc
    (band_compact h ks (by norm_num : (0:ℝ) < 1/8) (1/4))
    (band_open h (1/10) (1/3))
    (fun x hx => ⟨lt_of_lt_of_le (by norm_num) hx.1,lt_of_le_of_lt hx.2 (by norm_num)⟩)
    (fun x hx => ⟨hx.1.le,le_trans hx.2.le (by norm_num : (1:ℝ)/3 ≤ 9/10)⟩)
    pL pt pc
  obtain ⟨l,pl,hl⟩ := uniform_plateau (φ := φ) gas a b k e o s inc
    (band_compact h ks (by norm_num : (0:ℝ) < 3/4) (7/8))
    (band_open h (2/3) (9/10))
    (fun x hx => ⟨lt_of_lt_of_le (by norm_num) hx.1,lt_of_le_of_lt hx.2 (by norm_num)⟩)
    (fun x hx => ⟨le_trans (by norm_num : (1:ℝ)/10 ≤ 2/3) hx.1.le,hx.2.le⟩)
    pL pt pc
  obtain ⟨q,pq,hq⟩ := uniform_plateau (φ := φ) gas a b k e o s inc
    (band_compact h ks (by norm_num : (0:ℝ) < 1/8) (7/8))
    (band_open h (1/10) (9/10))
    (fun x hx => ⟨lt_of_lt_of_le (by norm_num) hx.1,lt_of_le_of_lt hx.2 (by norm_num)⟩)
    (fun _ hx => ⟨hx.1.le,hx.2.le⟩) pL pt pc
  let τ := min r (min l (min q ((1/4)/C)))
  have z : τ ≤ min l (min q ((1/4)/C)) := min_le_right _ _
  have y := z.trans (min_le_right _ _)
  have j : τ < T := (min_le_left _ _).trans_lt pr.2
  have p₀ : ‖(0:Space)‖ ≤ L := by simpa using pL.le
  refine ⟨τ,⟨lt_min pr.1 (lt_min pl.1 (lt_min pq.1 (by positivity))),j⟩,?_⟩
  intro u c hc sol jets
  refine ⟨⟨?_,?_,?_⟩,?_⟩
  · intro t ht x hx
    exact hr p₀ (fun _ hy => ramp_low hy.2 c) sol jets t
      (subtime (min_le_left _ _) ht) x (Ioo_subset_Icc_self hx)
  · intro t ht x hx
    exact hl hc (fun _ hy => ramp_high hy.1 c) sol jets t
      (subtime (z.trans (min_le_left _ _)) ht) x (Ioo_subset_Icc_self hx)
  · intro t ht x hx
    have g : |u t x MHD.den - data χ φ c B x MHD.den| ≤ C*|t| :=
      jets.displacement sol ((abs_le.mpr ht).trans_lt j) MHD.den (w := []) (by simp) x
    have d : data χ φ c B x MHD.den = 0 := by
      rw [data_eq (e _ (in_buffer hx))]
      simp [MHD.pack,MHD.den]
    rw [d,sub_zero,mul_comm] at g
    exact g.trans ((le_div_iff₀ pc).mp ((abs_le.mpr ht).trans (y.trans (min_le_right _ _))))
  rintro rfl t ht x hx
  have m := hq p₀ (fun _ _ => by simp [ramp]) sol jets t
    (subtime (y.trans (min_le_left _ _)) ht) x (Ioo_subset_Icc_self hx)
  rw [m.1,slide,smul_zero,sub_zero]
  rfl

end Drift

end Evolution

end WallPath.Nonlinear
end Persist.GraphMetric
end PlasmaLean.Circular.Construction.Flow
