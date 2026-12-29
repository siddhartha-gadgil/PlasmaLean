/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphWallFiniteEvolutionHomologyOuterRatio

/-! # The relative homotopy built by composing two material maps -/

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

namespace Outer

variable {R : ℝ → Space ≃ₜ Space} {D E W : Set Space}
    {s t r δ L M μ p q γ : ℝ} {V X B : Space → Space} {x : Space}


theorem track_of_path {Φ χ : Space ≃ₜ Space} {Q : ℝ → Space ≃ₜ Space}
    (o : IsOpen E) (c : Regular Q) (z : Q 0 = Φ) (p : Q 1 = χ)
    (h : ∀ t ∈ Icc (0:ℝ) 1, EqOn (Q t) id Wᶜ ∧ Q t '' W = W ∧
      Q t '' frontier E = Φ '' frontier E) : Track E W Φ χ := by
  have u (x : Space) : Continuous (fun t => Q t x) :=
    c.continuous.comp (continuous_id.prodMk continuous_const)
  have i (t) (ht : t ∈ Icc (0:ℝ) 1) := cell o z u (fun _ k => (h _ k).2.2) ht
  have k : Φ '' W = W := z ▸ (h _ (left_mem_Icc.mpr zero_le_one)).2.1
  have j (t) (ht : t ∈ Icc (0:ℝ) 1) : Q t '' (W \ E) = Φ '' (W \ E) := by
    rw [image_sdiff (Q t).injective,image_sdiff Φ.injective,(h _ ht).2.1,k,i t ht]
  have m := right_mem_Icc.mpr (zero_le_one : (0:ℝ) ≤ 1)
  refine ⟨p ▸ (i 1 m).symm,p ▸ (j 1 m).symm,
    fun y => Q y.1 y.2,c,?_,?_,?_⟩
  · simp only [z]
  · simp only [p]
  intro s hs
  exact ⟨(h s hs).1,fun x hx => (j s hs).subset (mem_image_of_mem _ hx)⟩

theorem Wide.track (a : Wide E W R V δ M)
    {G : ℝ → Space ≃ₜ Space} {f : ℝ → ℝ}
    (o : IsOpen E) (b : Regular G) (c : ContDiff ℝ 2 f)
    (z : G 0 = Homeomorph.refl _) (p : f 0 = 0)
    (j : ∀ t ∈ Icc (0:ℝ) 1, |f t| < window δ)
    (h : ∀ t ∈ Icc (0:ℝ) 1, EqOn (G t) id Wᶜ ∧ G t '' W = W ∧
      G t '' frontier E = R (f t) '' frontier E) :
    Track E W (R (f 1)) (G 1) := by
  obtain ⟨g,d,x,y,e⟩ := rescale c p j
  let Q := fun t => (G t).trans (R (g t))
  have u : Regular Q :=
    a.regular.comp ((d.comp contDiff_fst).prodMk b)
  apply track_of_path o u
  · ext1 v
    simp [Q,z,x]
  · ext1 v
    simp [Q,y,a.base]
  intro t ht
  obtain ⟨i,w,q⟩ := h t ht
  obtain ⟨m,l⟩ := e _ ht
  have r := a.charts _ m
  have k := in_range (j _ ht)
  refine ⟨?_,?_,?_⟩
  · intro v hv
    change R (g t) (G t v) = v
    rw [i hv,id]
    exact r.fixed hv
  · change (R (g t) ∘ G t) '' W = W
    rw [image_comp,w,r.keep]
  change (R (g t) ∘ G t) '' frontier E = _
  rw [image_comp,q,← image_comp]
  apply EqOn.image_eq
  intro v hv
  have w := frontier_subset_closure hv
  rw [Function.comp_apply,r.chart,a.applied k w,Pi.smul_apply,a.band _ k v w,
    a.applied (in_range (j _ (right_mem_Icc.mpr zero_le_one))) w,
    ← l,mul_smul,add_smul 1 (g t),one_smul]

end Outer

end Homology

end Evolution

end WallPath.Nonlinear
end Persist.GraphMetric
end PlasmaLean.Circular.Construction.Flow
