/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingOrbitRecovery
public import Mathlib.Analysis.Normed.Operator.Banach
public import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.Quotient

/-! # Banach presentations of regularity classes

The closed graph theorem promotes qualitative preservation of an embedded
Banach space into uniform linear and bilinear operator bounds.
-/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist

open Set Filter Topology

variable {E F G : Type} [NormedAddCommGroup E] [NormedAddCommGroup F]
    [NormedAddCommGroup G] [NormedSpace ℝ E] [NormedSpace ℝ F] [NormedSpace ℝ G]

/-- A predicate given by membership in a continuously embedded Banach space. -/
def Presented (S : E → Prop) :=
  ∃ (X : Type) (_ : NormedAddCommGroup X) (_ : NormedSpace ℝ X) (_ : CompleteSpace X)
    (J : X →L[ℝ] E), Function.Injective J ∧ ∀ x, S x ↔ ∃ y, J y = x

namespace Presented

variable {S T : E → Prop}

/-- Closed systems of linear constraints can have nonunique witnesses.
Quotienting out the kernel gives a genuine embedding. -/
theorem range [CompleteSpace F] (A : F →L[ℝ] E) (h : ∀ x, S x ↔ ∃ y, A y = x) :
    Presented S := by
  let K := A.ker
  have : IsClosed (K : Set F) := A.isClosed_ker
  let J := K.liftQL A le_rfl
  have m (x : F) : J (K.mkQ x) = A x := rfl
  refine ⟨F ⧸ K,inferInstance,inferInstance,inferInstance,J,?_,fun x => ?_⟩
  · apply (injective_iff_map_eq_zero J).mpr
    intro z hz
    obtain ⟨x,rfl⟩ := K.mkQ_surjective z
    exact (Submodule.Quotient.mk_eq_zero K).mpr hz
  · rw [h]
    constructor
    · rintro ⟨y,rfl⟩
      exact ⟨K.mkQ y,m y⟩
    · rintro ⟨z,rfl⟩
      obtain ⟨x,rfl⟩ := K.mkQ_surjective z
      exact ⟨x,(m x).symm⟩

theorem full [CompleteSpace E] : Presented (fun _ : E => True) := by
  exact range (ContinuousLinearMap.id ℝ E) (by simp)

/-- A closed linear subspace is presented by the inherited norm. -/
theorem closed [CompleteSpace E] (A : Submodule ℝ E) (c : IsClosed (A : Set E)) :
    Presented (fun x => x ∈ A) := by
  have := c.completeSpace_coe
  exact range A.subtypeL (by simp)

theorem inter (s : Presented S) (t : Presented T) :
    Presented (fun x => S x ∧ T x) := by
  obtain ⟨X,_,_,_,J,_,e⟩ := s
  obtain ⟨Y,_,_,_,I,_,d⟩ := t
  let M : X × Y →L[ℝ] E := J.comp (ContinuousLinearMap.fst ℝ X Y)
  let N : X × Y →L[ℝ] E := I.comp (ContinuousLinearMap.snd ℝ X Y)
  let K := (M-N).ker
  have := (M-N).isClosed_ker.completeSpace_coe
  apply range (M.comp K.subtypeL)
  intro x
  rw [e,d]
  constructor
  · rintro ⟨⟨u,rfl⟩,⟨v,hv⟩⟩
    exact ⟨⟨(u,v),show J u - I v = 0 from sub_eq_zero.mpr hv.symm⟩,rfl⟩
  · rintro ⟨⟨⟨u,v⟩,h⟩,rfl⟩
    exact ⟨⟨u,rfl⟩,⟨v,(sub_eq_zero.mp (show J u - I v = 0 from h)).symm⟩⟩

/-- A linear operator whose values have additional regularity lifts continuously. -/
theorem lift [CompleteSpace F] [CompleteSpace G] (J : G →L[ℝ] E)
    (inj : Function.Injective J) (A : F →L[ℝ] E) (h : ∀ x, ∃ y, J y = A x) :
    ∃ T : F →L[ℝ] G, ∀ x, J (T x) = A x := by
  choose f hf using h
  let L : F →ₗ[ℝ] G := {
    toFun := f
    map_add' := fun x y => inj (by rw [map_add,hf,hf,hf,map_add])
    map_smul' := fun t x => inj (by simp [hf]) }
  have c : Continuous L := by
    apply L.continuous_of_seq_closed_graph
    intro v x y hv hw
    apply inj
    refine (tendsto_nhds_unique ((J.continuous.tendsto _).comp hw) ?_)
    change Tendsto (fun i => J (f (v i))) atTop (𝓝 (J (f x)))
    simp_rw [hf]
    exact (A.continuous.tendsto _).comp hv
  exact ⟨⟨L,c⟩,hf⟩

/-- Bilinear preservation gives a joint estimate by two closed-graph arguments. -/
theorem bilinear {H : Type} [NormedAddCommGroup H] [NormedSpace ℝ H]
    [CompleteSpace H] [CompleteSpace F] [CompleteSpace G]
    (J : G →L[ℝ] E) (inj : Function.Injective J) (A : H →L[ℝ] F →L[ℝ] E)
    (h : ∀ x y, ∃ z, J z = A x y) :
    ∃ T : H →L[ℝ] F →L[ℝ] G, ∀ x y, J (T x y) = A x y := by
  let B : (F →L[ℝ] G) →L[ℝ] (F →L[ℝ] E) := ContinuousLinearMap.compL ℝ F G E J
  have ib : Function.Injective B := by
    intro x y e
    exact ContinuousLinearMap.ext fun z => inj (DFunLike.congr_fun e z)
  obtain ⟨T,t⟩ := lift B ib A (fun x => by
    obtain ⟨L,l⟩ := lift J inj (A x) (h x)
    exact ⟨L,ContinuousLinearMap.ext l⟩)
  exact ⟨T,fun x y => DFunLike.congr_fun (t x) y⟩

theorem image (s : Presented S) (A : E →L[ℝ] F) :
    Presented (fun y => ∃ x, S x ∧ A x = y) := by
  obtain ⟨X,_,_,_,J,_,e⟩ := s
  apply range (A.comp J)
  intro y
  simp_rw [e,ContinuousLinearMap.comp_apply]
  constructor
  · rintro ⟨x,⟨u,rfl⟩,rfl⟩
    exact ⟨u,rfl⟩
  · rintro ⟨u,rfl⟩
    exact ⟨J u,⟨u,rfl⟩,rfl⟩

/-- Presentation of the common nullspace of an arbitrary family of tests. -/
theorem constraints [CompleteSpace E] {ι : Type*} (A : ι → E →L[ℝ] F) :
    Presented (fun x => ∀ i, A i x = 0) := by
  let V := ⨅ i, (A i).ker
  have c : IsClosed (V : Set E) := by
    rw [show (V : Set E) = ⋂ i, ((A i).ker : Set E) by ext; simp [V]]
    exact isClosed_iInter fun i => (A i).isClosed_ker
  simpa only [V,Submodule.mem_iInf,LinearMap.mem_ker,ContinuousLinearMap.coe_coe] using closed V c

/-- Equalities between two collections of observations produce a Banach domain,
including cases where the auxiliary family is not unique. -/
theorem matching [CompleteSpace E] [CompleteSpace F] {ι : Type*}
    (A : ι → E →L[ℝ] G) (B : ι → F →L[ℝ] G) :
    Presented (fun x => ∃ y, ∀ i, A i x = B i y) := by
  let P := ContinuousLinearMap.fst ℝ E F
  let Q := ContinuousLinearMap.snd ℝ E F
  have h := (constraints (fun i => (A i).comp P - (B i).comp Q)).image P
  have e : (fun y => ∃ p, (∀ i, ((A i).comp P - (B i).comp Q) p = 0) ∧ P p = y) =
      (fun x => ∃ y, ∀ i, A i x = B i y) := by
    funext x
    apply propext
    constructor
    · rintro ⟨⟨u,v⟩,w,rfl⟩
      exact ⟨v,fun i => sub_eq_zero.mp (w i)⟩
    · rintro ⟨v,w⟩
      exact ⟨(x,v),fun i => sub_eq_zero.mpr (w i),rfl⟩
  rwa [← e]

theorem preimage [CompleteSpace F] (s : Presented S) (A : F →L[ℝ] E) :
    Presented (fun x => S (A x)) := by
  obtain ⟨X,_,_,_,J,_,e⟩ := s
  have h := matching (fun _ : Unit => A) (fun _ => J)
  simpa only [forall_const,show ∀ x y, A x = J y ↔ J y = A x from fun _ _ => eq_comm,← e]
    using h

theorem prod {R : F → Prop} (s : Presented S) (r : Presented R) :
    Presented (fun p : E × F => S p.1 ∧ R p.2) := by
  obtain ⟨X,_,_,_,J,_,e⟩ := s
  obtain ⟨Y,_,_,_,I,_,d⟩ := r
  apply range (J.prodMap I)
  rintro ⟨x,y⟩
  rw [e,d]
  constructor
  · rintro ⟨⟨u,rfl⟩,⟨v,rfl⟩⟩
    exact ⟨(u,v),rfl⟩
  · rintro ⟨⟨u,v⟩,h⟩
    exact ⟨⟨u,congrArg Prod.fst h⟩,⟨v,congrArg Prod.snd h⟩⟩
