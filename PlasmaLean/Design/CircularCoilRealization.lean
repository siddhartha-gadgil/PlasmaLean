/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularCoilApproximation
public import PlasmaLean.Design.CircularCoilCorrectFredholm
public import PlasmaLean.Design.CircularCoilNearby

/-! # Exact solutions using finitely many pairwise disjoint sources -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.CoilControl
open Set Filter Topology Fields

variable {X H Y : Type*}
  [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
  [NormedAddCommGroup H] [NormedSpace ℝ H] [CompleteSpace H]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]
  {F : X × H → Y} {h : H} {L : X →L[ℝ] Y} {D : H →L[ℝ] Y} {S : Set H}

def incident (A : Set (Source H)) : Set H := (fun s => s.field 0) '' A

/-- Two finite index sets allow the same field to occur as a base field and
a control. Every translated curve is disjoint from all the others. Feasibility
persists for arbitrary small changes of the individual fields. -/
def FiniteSolution (F : X × H → Y) (A : Set (Source H)) (W : Set (X × H)) : Prop :=
  ∃ (u t : Finset H) (s : (↥u ⊕ ↥t) → Source H) (v : (↥u ⊕ ↥t) → Space),
    (∀ i, s i ∈ A) ∧ (∀ i, v i ∈ (s i).clearance) ∧
    Pairwise (fun i j => Disjoint (range (fun z => (s i).curve z + v i))
      (range (fun z => (s j).curve z + v j))) ∧
    ∀ᶠ w in 𝓝 (fun i => (s i).field (v i)), ∃ (x : X) (b : (↥u ⊕ ↥t) → ℝ),
      (x, ∑ i, b i • w i) ∈ W ∧ F (x, ∑ i, b i • w i) = 0

theorem finite_solution {A : Set (Source H)}
    (hf : ContDiffAt ℝ 1 F (0,h)) (base : F (0,h) = 0)
    (df : HasFDerivAt F (L.coprod D) (0,h)) (fred : L.IsFredholm)
    (ann : ∀ ℓ : Y →L[ℝ] ℝ, (∀ y ∈ L.range, ℓ y = 0) →
      (∀ v ∈ incident A, ℓ (D v) = 0) → ℓ = 0)
    (approx : h ∈ closure (Submodule.span ℝ (incident A) : Set H))
    {W : Set (X × H)} (nw : W ∈ 𝓝 ((0 : X),h)) : FiniteSolution F A W := by
  obtain ⟨t,sub,corr⟩ := correct_fredholm hf base df fred ann
  obtain ⟨u,w,hw,sol⟩ := corr.finite_near sub approx nw
  choose s mem fields using hw
  have eq : (fun i => (s i).field 0) = w := funext fields
  let P := fun z : (↥u ⊕ ↥t) → H => ∃ (x : X) (b : (↥u ⊕ ↥t) → ℝ),
    (x, ∑ i, b i • z i) ∈ W ∧ F (x, ∑ i, b i • z i) = 0
  have e : ∀ᶠ z in 𝓝 (fun i => (s i).field 0), P z := eq.symm ▸ sol
  obtain ⟨v,safe,disj,stable⟩ :=
    nearby s (P := fun z => ∀ᶠ y in 𝓝 z, P y) e.eventually_nhds
  exact ⟨u,t,s,v,mem,safe,disj,stable⟩

end PlasmaLean.Circular.CoilControl
