/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularCoilCorrection

/-! # Exact finite-source solutions via simultaneous perturbation -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.CoilControl
open Set Filter Topology

variable {X H Y : Type*}
  [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup H] [NormedSpace ℝ H]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]
  {F : X × H → Y} {h : H} {L : X →L[ℝ] Y} {D : H →L[ℝ] Y} {S : Set H}

omit [NormedSpace ℝ X] [NormedSpace ℝ Y] in
/-- Perturb all generating fields, including those approximating the base field.
The set W may constrain both the shape and the total corrected field. -/
theorem Corrects.finite_near {t : Finset H}
    (corr : Corrects F h t) (sub : (↑t : Set H) ⊆ S)
    (approx : h ∈ closure (Submodule.span ℝ S : Set H))
    {W : Set (X × H)} (nw : W ∈ 𝓝 ((0 : X),h)) :
    ∃ (u : Finset H) (v : (↥u ⊕ ↥t) → H), (∀ i, v i ∈ S) ∧
      ∀ᶠ v' in 𝓝 v, ∃ (x : X) (b : (↥u ⊕ ↥t) → ℝ),
        (x, ∑ i, b i • v' i) ∈ W ∧ F (x, ∑ i, b i • v' i) = 0 := by
  classical
  obtain ⟨g,z,c,e⟩ := corr
  let A := fun p : H × (↥t → H) => ((g p).1, p.1 + ∑ i, (g p).2 i • p.2 i)
  let p₀ : H × (↥t → H) := (h,Subtype.val)
  have a0 : A p₀ = (0,h) := by simp [A,p₀,z]
  have ca : ContinuousAt A p₀ := by
    have cg : ContinuousAt g p₀ := c
    unfold A
    fun_prop
  have good : ∀ᶠ p in 𝓝 p₀, A p ∈ W ∧ F (A p) = 0 :=
    (ca.eventually (show ∀ᶠ a in 𝓝 (A p₀), a ∈ W by rwa [a0])).and e
  have n : ∀ᶠ y in 𝓝 h, ∀ᶠ p in 𝓝 (y,(Subtype.val : ↥t → H)), A p ∈ W ∧ F (A p) = 0 :=
    (continuousAt_id.prodMk_nhds continuousAt_const).eventually good.eventually_nhds
  obtain ⟨y,hy,mem⟩ := mem_closure_iff_nhds.mp approx _ n
  obtain ⟨b,u,su,_,sum⟩ := Submodule.mem_span_iff_exists_finset_subset.mp mem
  let v : (↥u ⊕ ↥t) → H := Sum.elim Subtype.val Subtype.val
  let B := fun w : (↥u ⊕ ↥t) → H =>
    (∑ i : ↥u, b i • w (.inl i), fun i : ↥t => w (.inr i))
  have cb : Continuous B := by unfold B; fun_prop
  have be : B v = (y,(Subtype.val : ↥t → H)) := by
    refine Prod.ext ?_ rfl
    change ∑ i : ↥u, b i • (i : H) = y
    exact (Finset.sum_attach u (fun j => b j • j)).trans sum
  refine ⟨u,v,?_,?_⟩
  · rintro (i|i)
    · exact su i.property
    · exact sub i.property
  have evt : ∀ᶠ p in 𝓝 (B v), A p ∈ W ∧ F (A p) = 0 := by rwa [be]
  filter_upwards [(cb.continuousAt (x := v)).eventually evt] with w hw
  refine ⟨(g (B w)).1,Sum.elim (fun i => b i) (g (B w)).2,?_⟩
  simp only [Fintype.sum_sum_type,Sum.elim_inl,Sum.elim_inr]
  exact hw

end PlasmaLean.Circular.CoilControl
