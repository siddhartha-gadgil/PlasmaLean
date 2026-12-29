/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphWallFiniteEvolutionInteriorHomologyExact

/-! # A single comparison cylinder for all bounded expansion rates -/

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

variable {φ : Space → ℝ} {Ω K S : Set Space} {B : Space → Space} {μ p ρ γ : ℝ}
    {x y : Space} {k t T τ L C : ℝ} {u : ℝ → Profile MHD.Index} {χ : Space → ℝ}
    {I : Set ℝ} {Z : ℝ → ℝ → Profile MHD.Index}

/-- Uniform control of the inverse affine map and the coefficients
before solving the comparison problem. -/
theorem window (L : ℝ) (g : IsCompact K) (o : IsOpen Ω) (m : K ⊆ Ω) :
    ∃ q > (0:ℝ), ∀ k ∈ Icc (-L) L, ∀ t ∈ Icc (-q) q, 0 < a k t ∧
      |(a k t)⁻¹ ^ 3 - 1| ≤ 1/4 ∧ ∀ x ∈ K, (a k t)⁻¹ • x ∈ Ω := by
  let f : ℝ × ℝ × Space → ℝ := fun z => a z.2.1 z.1
  let V := {z : ℝ × ℝ × Space | 0 < f z ∧ |(f z)⁻¹ ^ 3 - 1| < 1/4 ∧
    (z.2.2 ∉ K ∨ (f z)⁻¹ • z.2.2 ∈ Ω)}
  have b : {0} ×ˢ (Icc (-L) L ×ˢ insert 0 K) ⊆ interior V := by
    rintro ⟨t,k,x⟩ ⟨rfl : t = 0,_,hx⟩
    let z := ((0:ℝ),k,x)
    have j : f z = 1 := a_initial k
    have c : ContinuousAt f z :=
      (show Continuous f by unfold f a; fun_prop).continuousAt
    have i := c.inv₀ (by rw [j]; norm_num)
    have y : 0 < f z := by rw [j]; norm_num
    have l : |(f z)⁻¹ ^ 3 - 1| < 1/4 := by rw [j]; norm_num
    have h : ∀ᶠ w in 𝓝 z, w.2.2 ∉ K ∨ (f w)⁻¹ • w.2.2 ∈ Ω := by
      by_cases e : x ∈ K
      · have n : (f z)⁻¹ • z.2.2 ∈ Ω := by rw [j,inv_one,one_smul]; exact m e
        exact ((i.smul continuousAt_snd.snd).eventually (o.mem_nhds n)).mono fun _ => Or.inr
      exact (continuousAt_snd.snd.eventually (g.isClosed.isOpen_compl.mem_nhds
        (show z.2.2 ∈ Kᶜ from e))).mono fun _ => Or.inl
    apply mem_interior_iff_mem_nhds.mpr
    filter_upwards [c.eventually (lt_mem_nhds y),
      (((i.pow 3).sub continuousAt_const).abs).eventually (gt_mem_nhds l),h] with w hw hy hz
    exact ⟨hw,hy,hz⟩
  obtain ⟨U,W,d,_,r,v,s⟩ := generalized_tube_lemma isCompact_singleton
    (isCompact_Icc.prod (g.insert 0)) isOpen_interior b
  obtain ⟨δ,pδ,j⟩ := nhds_basis_closedBall.mem_iff.mp (d.mem_nhds (r (mem_singleton _)))
  have h : ∀ t ∈ Icc (-δ) δ, ∀ k ∈ Icc (-L) L, ∀ x ∈ insert 0 K, (t,k,x) ∈ V := by
    intro t ht k hk x hx
    exact interior_subset (s ⟨j (mem_closedBall_zero_iff.mpr (abs_le.mpr ht)),v ⟨hk,hx⟩⟩)

  refine ⟨δ,pδ,?_⟩
  intro k hk t ht
  have w := h _ ht _ hk 0 (mem_insert _ _)
  refine ⟨w.1,w.2.1.le,?_⟩
  intro x hx
  exact (h _ ht _ hk x (mem_insert_of_mem _ hx)).2.2.resolve_left (not_not.mpr hx)

end Homology

end Evolution

end WallPath.Nonlinear
end Persist.GraphMetric
end PlasmaLean.Circular.Construction.Flow
