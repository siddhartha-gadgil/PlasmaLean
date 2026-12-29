/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphWallFiniteEvolutionInteriorExistence
public import PlasmaLean.Design.CircularMovingGraphWallFiniteEvolutionDriftData

/-! # Two-sided local coincidence in a quasilinear symmetric system -/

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

namespace Interior.Cone

open Hyperbolic

variable {ι : Type} [Fintype ι] {A : Coeff ι} {ν : ι → (ι → ℝ) → ℝ}
    {u v : ℝ × Space → ι → ℝ} {K S : Set Space} {z : ℝ × Space} {T R : ℝ}

def reverse : (ℝ × Space) →L[ℝ] (ℝ × Space) :=
  (-(ContinuousLinearMap.fst ℝ ℝ Space)).prod (ContinuousLinearMap.snd ℝ ℝ Space)

theorem backwards (h : Symmetric A ν) : Symmetric (-A) ν := by
  refine ⟨⟨fun a i j => (h.smooth a i j).neg,?_⟩,h.metric,h.lower,?_⟩
  · obtain ⟨K,k,m⟩ := h.support
    exact ⟨K,k,fun a i j x hx w => neg_eq_zero.mpr (m a i j x hx w)⟩
  intro a i j x w
  simp only [Pi.neg_apply,mul_neg,h.symm a i j x w]

theorem backwards_at (d : DifferentiableAt ℝ u (reverse z)) (f : At A u (reverse z)) :
    At (-A) (u ∘ reverse) z := by
  have m : reverse (direction none) = -direction none := by
    simp [reverse,direction]
  have l (a : Fin 3) : reverse (direction (some a)) = direction (some a) := by
    simp [reverse,direction]
  intro i
  rw [fderiv_comp _ d reverse.differentiableAt,reverse.hasFDerivAt.fderiv]
  simp only [ContinuousLinearMap.comp_apply,m,l,map_neg,Pi.neg_apply,f i,neg_mul,
    Finset.sum_neg_distrib,Function.comp_apply]
  rfl

theorem inward (h : Symmetric A ν) (k : IsCompact K) (p : 0 < T) (q : 0 < R)
    (a : ∀ z ∈ Icc 0 T ×ˢ K, ContDiffAt ℝ 2 u z)
    (b : ∀ z ∈ Icc 0 T ×ˢ K, ContDiffAt ℝ 2 v z)
    (f : ∀ z ∈ Icc 0 T ×ˢ K, At A u z) (g : ∀ z ∈ Icc 0 T ×ˢ K, At A v z)
    (sub : ∀ x ∈ S, closedBall x R ⊆ K)
    (init : ∀ x ∈ S, ∀ y ∈ closedBall x R, u (0,y) = v (0,y)) :
    ∃ τ ∈ Ioc 0 T, ∀ t ∈ Icc 0 τ, ∀ x ∈ S, u (t,x) = v (t,x) := by
  obtain ⟨c,d,r⟩ := compare h k a b f g
  let τ := min T (R/(c+1))
  have e : 0 < τ := by unfold τ; positivity
  refine ⟨τ,⟨e,min_le_left _ _⟩,?_⟩
  intro t ht x hx
  have z : t ∈ Icc 0 T := ⟨ht.1,ht.2.trans (min_le_left _ _)⟩
  have j : c*t < R := by
    have w := (le_div_iff₀ (by positivity : 0 < c+1)).mp (min_le_right T (R/(c+1)))
    have l := mul_le_mul_of_nonneg_left ht.2 d
    change τ * (c+1) ≤ R at w
    nlinarith
  exact r (sub x hx) (init x hx) t z x (by simpa using j)

/-- Coinciding initial profiles on a fixed neighborhood of S force
coincidence for both positive and negative times on S. -/
theorem symmetric_coincidence (h : Symmetric A ν) (k : IsCompact K) (p : 0 < T) (q : 0 < R)
    (a : ∀ z ∈ Icc (-T) T ×ˢ K, ContDiffAt ℝ 2 u z)
    (b : ∀ z ∈ Icc (-T) T ×ˢ K, ContDiffAt ℝ 2 v z)
    (f : ∀ z ∈ Icc (-T) T ×ˢ K, At A u z) (g : ∀ z ∈ Icc (-T) T ×ˢ K, At A v z)
    (sub : ∀ x ∈ S, closedBall x R ⊆ K)
    (init : ∀ x ∈ S, ∀ y ∈ closedBall x R, u (0,y) = v (0,y)) :
    ∃ τ ∈ Ioc 0 T, ∀ t ∈ Icc (-τ) τ, ∀ x ∈ S, u (t,x) = v (t,x) := by
  have l (z) (hz : z ∈ Icc 0 T ×ˢ K) : z ∈ Icc (-T) T ×ˢ K :=
    ⟨⟨(neg_nonpos.mpr p.le).trans hz.1.1,hz.1.2⟩,hz.2⟩
  have r (z) (hz : z ∈ Icc 0 T ×ˢ K) : reverse z ∈ Icc (-T) T ×ˢ K :=
    ⟨⟨neg_le_neg hz.1.2,(neg_nonpos.mpr hz.1.1).trans p.le⟩,hz.2⟩
  obtain ⟨σ,e,m⟩ := inward h k p q (fun z hz => a z (l z hz)) (fun z hz => b z (l z hz))
    (fun z hz => f z (l z hz)) (fun z hz => g z (l z hz)) sub init
  have y (x) (hx : x ∈ S) (w) (hw : w ∈ closedBall x R) :
      (u ∘ reverse) (0,w) = (v ∘ reverse) (0,w) := by
    change u (-0,w) = v (-0,w)
    simpa using init x hx w hw
  obtain ⟨δ,j,n⟩ := inward (backwards h) k p q
    (fun z hz => (a _ (r z hz)).comp z reverse.contDiff.contDiffAt)
    (fun z hz => (b _ (r z hz)).comp z reverse.contDiff.contDiffAt)
    (fun z hz => backwards_at ((a _ (r z hz)).differentiableAt (by norm_num)) (f _ (r z hz)))
    (fun z hz => backwards_at ((b _ (r z hz)).differentiableAt (by norm_num)) (g _ (r z hz)))
    sub y
  refine ⟨min σ δ,⟨lt_min e.1 j.1,(min_le_left _ _).trans e.2⟩,?_⟩
  intro t ht x hx
  rcases le_total 0 t with pt | pt
  · exact m _ ⟨pt,ht.2.trans (min_le_left _ _)⟩ _ hx
  have w := n (-t) ⟨neg_nonneg.mpr pt,(neg_le.mp ht.1).trans (min_le_right _ _)⟩ x hx
  change u (- -t,x) = v (- -t,x) at w
  simpa using w

end Interior.Cone

end Evolution

end WallPath.Nonlinear
end Persist.GraphMetric
end PlasmaLean.Circular.Construction.Flow
