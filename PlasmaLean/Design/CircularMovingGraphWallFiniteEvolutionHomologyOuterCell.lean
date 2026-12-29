/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphWallFiniteEvolutionHomologyOuterWide

/-! # A deformation keeping the frontier set fixed preserves the plasma region -/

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


theorem stays {f : ℝ → Space} (o : IsOpen E) (c : Continuous f)
    (h : ∀ t ∈ Icc (0:ℝ) 1, f t ∈ frontier E ↔ f 0 ∈ frontier E)
    (ht : t ∈ Icc 0 1) : f t ∈ E ↔ f 0 ∈ E := by
  by_cases b : f 0 ∈ frontier E
  · have g := (h t ht).mpr b
    rw [o.frontier_eq] at b g
    exact iff_of_false g.2 b.2
  have j : f '' Icc (0:ℝ) 1 ⊆ E ∪ (closure E)ᶜ := by
    rintro _ ⟨x,hx,rfl⟩
    by_cases i : f x ∈ E
    · exact Or.inl i
    refine Or.inr (fun z => b ((h x hx).mp ?_))
    rw [o.frontier_eq]
    exact ⟨z,i⟩
  have u := mem_image_of_mem f ht
  have v := mem_image_of_mem f (left_mem_Icc.mpr zero_le_one)
  have d : Disjoint E (closure E)ᶜ := disjoint_left.mpr (fun _ x y => y (subset_closure x))
  rcases (isPreconnected_Icc.image f c.continuousOn).subset_or_subset
      o isClosed_closure.isOpen_compl d j with k|k
  · exact iff_of_true (k u) (k v)
  exact iff_of_false (fun i => k u (subset_closure i)) (fun i => k v (subset_closure i))

theorem cell {Φ : Space ≃ₜ Space} (o : IsOpen E) (z : R 0 = Φ)
    (c : ∀ x, Continuous (fun t => R t x))
    (h : ∀ t ∈ Icc (0:ℝ) 1, R t '' frontier E = Φ '' frontier E)
    (ht : t ∈ Icc 0 1) : R t '' E = Φ '' E := by
  ext y
  obtain ⟨x,rfl⟩ := (R t).surjective y
  let f := fun i => Φ.symm (R i x)
  have g (i) (hi : i ∈ Icc (0:ℝ) 1) : f i ∈ frontier E ↔ f 0 ∈ frontier E := by
    unfold f
    rw [z,Homeomorph.symm_apply_apply,← Φ.injective.mem_set_image,
      Homeomorph.apply_symm_apply,← h i hi,(R i).injective.mem_set_image]
  have e := stays o (Φ.symm.continuous.comp (c x)) g ht
  change Φ.symm (R t x) ∈ E ↔ Φ.symm (R 0 x) ∈ E at e
  rw [(R t).injective.mem_set_image,Φ.image_eq_preimage_symm,mem_preimage,e,z,
    Homeomorph.symm_apply_apply]

end Outer

end Homology

end Evolution

end WallPath.Nonlinear
end Persist.GraphMetric
end PlasmaLean.Circular.Construction.Flow
