/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphWallFiniteEvolutionInteriorDriftStart

/-! # Matching a rigid profile on a spatial plateau -/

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

/-- Compact spatial data at time zero admit a common symmetric time
window for any open spacetime condition. -/
theorem window (k : IsCompact K) {D : Set (ℝ × Space)} (h : ∀ x ∈ K, D ∈ 𝓝 (0,x)) :
    ∃ r > (0:ℝ), Icc (-r) r ×ˢ K ⊆ D := by
  have m : {0} ×ˢ K ⊆ interior D := by
    rintro ⟨t,x⟩ ⟨rfl : t = 0,hx⟩
    exact mem_interior_iff_mem_nhds.mpr (h _ hx)
  obtain ⟨U,W,o,_,w,l,s⟩ := generalized_tube_lemma isCompact_singleton k isOpen_interior m
  obtain ⟨r,pr,j⟩ := nhds_basis_closedBall.mem_iff.mp (o.mem_nhds (w (mem_singleton _)))
  refine ⟨r,pr,?_⟩
  rintro ⟨t,x⟩ ⟨ht,hx⟩
  have a : t ∈ closedBall (0:ℝ) r := by simpa [Real.norm_eq_abs] using abs_le.mpr ht
  exact interior_subset (s ⟨j a,l hx⟩)

theorem subtime {r s : ℝ} (m : r ≤ s) : Icc (-r) r ⊆ Icc (-s) s :=
  Icc_subset_Icc (neg_le_neg m) m

/-- On a compact set strictly inside the initial plateau the Cauchy
solution is the translated curl-free background for a common interval. -/
theorem plateau {V : Set Space} {w : Space}
    (gas : MHD.Gas μ p ρ γ) (a : ContDiff ℝ ∞ χ) (b : HasCompactSupport χ)
    (k : IsCompact K) (e : ∀ x ∈ K, χ x = 1)
    (o : IsOpen Ω) (s : Side Ω B) (inc : K ⊆ Ω)
    (j : IsCompact S) (v : IsOpen V) (l : S ⊆ V) (m : V ⊆ K)
    (r : ∀ x ∈ V, ramp φ c x = w) (ht : 0 < T)
    (sol : Solves (MHD.matrix μ p ρ γ χ) (data χ φ c B) T u) :
    ∃ τ ∈ Ioo 0 T, ∀ t ∈ Icc (-τ) τ, ∀ x ∈ S,
      u t x = slide w B t x ∧ x - t • w ∈ Ω := by
  obtain ⟨R,pR,hR⟩ := j.exists_cthickening_subset_open v l
  have g (x) (hx : x ∈ S) := (closedBall_subset_cthickening hx R).trans hR
  have init (x) (hx : x ∈ S) (y) (hy : y ∈ closedBall x R) :
      Function.uncurry u (0,y) = Function.uncurry (slide w B) (0,y) := by
    have n := g _ hx hy
    change u 0 y = slide w B 0 y
    rw [sol.initial,data_eq (e y (m n)),r _ n,slide,zero_smul,sub_zero]
  obtain ⟨q,pq,hq⟩ := window k (D := offset w ⁻¹' Ω) (fun x hx =>
    (o.preimage (offset w).continuous).mem_nhds (by
      change x - (0:ℝ) • w ∈ Ω
      simpa using inc hx))
  let L := min q (T/2)
  have pL : 0 < L := lt_min pq (half_pos ht)
  have tL : L < T := (min_le_right _ _).trans_lt (half_lt_self ht)
  have sh (z : ℝ × Space) (hz : z ∈ Icc (-L) L ×ˢ K) : z.2 - z.1 • w ∈ Ω :=
    hq ⟨subtime (min_le_left q (T/2)) hz.1,hz.2⟩
  have absT (z) (hz : z ∈ Icc (-L) L ×ˢ K) : |z.1| < T :=
    (abs_le.mpr hz.1).trans_lt tL
  obtain ⟨τ,d,f⟩ := Cone.symmetric_coincidence (MHD.matrix_symm gas a b) k pL pR
    (u := Function.uncurry u) (v := Function.uncurry (slide w B))
    (fun z hz => sol.smooth _ (absT z hz) _)
    (fun z hz => slide_regular (MHD.side_analytic o s (sh z hz)).contDiffAt)
    (fun z hz => Cone.actual sol (absT z hz) _)
    (fun z hz => slide_at (e _ hz.2) (MHD.side_analytic o s (sh z hz)).contDiffAt
      (s.curl _ (sh z hz)) μ p ρ γ)
    (fun x hx => (g x hx).trans m) init
  exact ⟨τ,⟨d.1,d.2.trans_lt tL⟩,fun t pt x hx =>
    ⟨f t pt x hx,sh (t,x) ⟨subtime d.2 pt,m (l hx)⟩⟩⟩

end Drift

end Evolution

end WallPath.Nonlinear
end Persist.GraphMetric
end PlasmaLean.Circular.Construction.Flow
