/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularCoilBlock
public import PlasmaLean.Design.CircularCoilImplicit
public import PlasmaLean.Design.CircularCoilSelection

/-! # Pressure correction with varying control fields -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.CoilControl
open Set Filter Topology

variable {X H Y : Type*}
  [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
  [NormedAddCommGroup H] [NormedSpace ℝ H] [CompleteSpace H]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]
  {F : X × H → Y} {h : H} {L : X →L[ℝ] Y} {D : H →L[ℝ] Y} {S : Set H}

omit [CompleteSpace H] in
theorem continuous_currents {ι : Type*} [Fintype ι] :
    Continuous (currents : (ι → H) → (ι → ℝ) →L[ℝ] H) := by
  unfold currents
  apply continuous_finsetSum
  intro i _
  exact ((ContinuousLinearMap.smulRightL ℝ ℝ ℝ (ι → ℝ) H)
    (ContinuousLinearMap.proj i)).continuous.comp (continuous_apply i)

/-- The same selected controls work when each field is perturbed. -/
def Corrects (F : X × H → Y) (h : H) (t : Finset H) : Prop :=
  ∃ g : (H × (↥t → H)) → X × (↥t → ℝ),
    g (h,Subtype.val) = 0 ∧ ContinuousAt g (h,Subtype.val) ∧
    ∀ᶠ p in 𝓝 (h,(Subtype.val : ↥t → H)),
      F ((g p).1, p.1 + ∑ i, (g p).2 i • p.2 i) = 0

theorem correct_restricted
    (hf : ContDiffAt ℝ 1 F (0,h)) (base : F (0,h) = 0)
    (df : HasFDerivAt F (L.coprod D) (0,h))
    (inj : Function.Injective L) (cl : IsClosed (L.range : Set Y))
    [FiniteDimensional ℝ (Y ⧸ L.range)]
    (ann : ∀ ℓ : Y →L[ℝ] ℝ, (∀ y ∈ L.range, ℓ y = 0) → (∀ v ∈ S, ℓ (D v) = 0) → ℓ = 0) :
    ∃ t : Finset H, (↑t : Set H) ⊆ S ∧ Corrects F h t := by
  obtain ⟨t,sub,ind,sp⟩ := select_controls _ cl D S ann
  obtain ⟨g,z,c,e⟩ := implicit_moving hf base df (block_bijective L D t inj ind sp)
  let A := fun p : H × (↥t → H) => (p.1,currents p.2)
  have ca : Continuous A := continuous_fst.prodMk (continuous_currents.comp continuous_snd)
  refine ⟨t,sub,g ∘ A,z,c.comp (f := A) ca.continuousAt,?_⟩
  filter_upwards [(ca.continuousAt (x := (h,(Subtype.val : ↥t → H)))).eventually e] with p hp
  change F ((g (A p)).1, p.1 + currents p.2 (g (A p)).2) = 0 at hp
  rwa [currents_apply] at hp

end PlasmaLean.Circular.CoilControl
