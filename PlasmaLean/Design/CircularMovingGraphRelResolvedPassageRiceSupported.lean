/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedPassageRiceEvent
public import PlasmaLean.Design.CircularMovingGraphRelResolvedPassageRiceEquality

/-! # Each directional count is carried by actual visitors -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
open Fields MeasureTheory Set Filter Topology Metric
open Bath.Burn Bath.Burn.Rel
open scoped NNReal ENNReal ContDiff RealInnerProductSpace
namespace Matched
namespace Resolved
namespace Orbit
namespace Magnetic
namespace Passage

namespace Rice

open Mild.Pulse.Spatial Cuts Bath.Burn.Retain Gross.Tree.Kinetic
open scoped Classical

variable {W D A : Set Space} {y : SI.System W} {i : Fin 4} {z : Book} {P : Measure Book}

open Gross.Tree Gross.Transition

variable {u : Jet Phase} {σ : ℝ}

variable {U : Set Space} {ℓ : ℝ}

theorem no_change (c : ContinuousOn (particlePosition z) I) (h : z ∉ hit (frontier A))
    {a b : ℝ} (p : a ∈ I) (q : b ∈ I) : side A z a = side A z b := by
  let f := particlePosition z
  have f₁ (t : ℝ) (k : t ∈ I) (m : f t ∈ closure A) : f t ∈ interior A :=
    by_contra fun r => h ⟨t,k,m,r⟩
  have f₂ : f '' I ⊆ interior A ∪ (closure A)ᶜ := by
    rintro _ ⟨t,k,rfl⟩
    by_cases w : f t ∈ closure A
    · exact Or.inl (f₁ t k w)
    exact Or.inr w
  have f₃ (s t : ℝ) (j : s ∈ I) (k : t ∈ I) (m : f s ∈ A) : f t ∈ A := by
    by_contra a
    have v : f s ∈ interior A := f₁ s j (subset_closure m)
    have w : f t ∉ closure A := fun b => a (interior_subset (f₁ t k b))
    obtain ⟨_,_,r,y⟩ := (isPreconnected_Icc.image f c) _ _ isOpen_interior
      isClosed_closure.isOpen_compl f₂ ⟨_,⟨s,j,rfl⟩,v⟩ ⟨_,⟨t,k,rfl⟩,w⟩
    exact y (subset_closure (interior_subset r))
  by_cases g : f a ∈ A
  · rw [side,side,indicator_of_mem g,indicator_of_mem (f₃ a b p q g)]
  rw [side,side,indicator_of_notMem g,indicator_of_notMem (mt (f₃ b a q p) g)]

theorem unsupported (c : ContinuousOn (particlePosition z) I)
    (h : z ∉ hit (frontier A)) (σ : ℝ) : passages A σ z = 0 := by
  apply le_antisymm _ bot_le
  apply iSup_le
  intro n
  apply le_of_eq
  apply ENNReal.ofReal_eq_zero.mpr
  unfold changes
  apply Finset.sum_nonpos
  intro j _
  rw [no_change (a:=instant (tick n j)) (b:=instant (tick n (j+1))) c h (tick n j).property (tick n (j+1)).property]
  simp

theorem supported (p : Process D y i P) (l : 0 < ℓ) (k : frontier A ⊆ U) :
    ∀ᵐ z ∂P, z ∉ reaching U ℓ → ∀ σ, passages (Gross.region A ℓ) σ z = 0 := by
  let H : Space ≃ₜ Space := Homeomorph.smulOfNeZero ℓ l.ne'
  have b : frontier (Gross.region A ℓ) ⊆ Gross.region U ℓ := by
    change frontier (H '' A) ⊆ H '' U
    rw [← H.image_frontier]
    exact image_mono k
  filter_upwards [p.histories,reached p l U] with z a j
  intro h σ
  apply unsupported a.1.snd.fst _ σ
  rintro ⟨t,g,f⟩
  exact h (j.mpr ⟨t,g,b f⟩)

theorem Exact.visitors (p : Process D y i P) (l : 0 < ℓ) (k : frontier A ⊆ U)
    {C : ℝ} (e : Exact P (Gross.region A ℓ) σ C) :
    (∫ z in reaching U ℓ, (passages (Gross.region A ℓ) σ z).toReal ∂P) = C := by
  apply Eq.trans _ e.mean
  apply setIntegral_eq_integral_of_ae_compl_eq_zero
  filter_upwards [supported p l k] with z h
  intro a
  rw [h a, ENNReal.toReal_zero]

end Rice
end Passage
end Magnetic
end Orbit
end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
