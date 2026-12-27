/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelMildScatterCharge

/-! # A separate ceiling for any set of species -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild
open Fields MeasureTheory Set Filter Topology

open Metric Real
open scoped NNReal


open scoped Interval


open MaxwellGroup Flight Flight.Species RelJump
open scoped ENNReal


variable (S : Set (Fin 6))

def marked (S : Set (Fin 6)) : Set Phase := {z | z.2.1 ∈ S}

theorem measurable_marked : MeasurableSet (marked S) :=
  (Set.toFinite S).measurableSet.preimage (measurable_fst.comp measurable_snd)

def selected (x : Total) : Total :=
  ((Lp.memLp x).indicator (measurable_marked S).nullMeasurableSet).toLp _

theorem selected_ae (x : Total) :
    ⇑(selected S x) =ᵐ[ν] (marked S).indicator (⇑x) := MemLp.coeFn_toLp _

theorem selected_size (x : Total) : ‖selected S x‖ ≤ 1 * ‖x‖ := by
  rw [one_mul]
  apply Lp.norm_le_norm_of_ae_le
  filter_upwards [selected_ae S x] with y e
  rw [e]
  by_cases h : y ∈ marked S <;> simp [h]

def mask : Total →L[ℝ] Total :=
  LinearMap.mkContinuous
    { toFun := selected S
      map_add' := by
        intro u v
        apply Lp.ext
        filter_upwards [selected_ae S (u+v),selected_ae S u,selected_ae S v,Lp.coeFn_add u v,
          Lp.coeFn_add (selected S u) (selected S v)] with x e i j a b
        rw [b,Pi.add_apply,i,j,e]
        by_cases h : x ∈ marked S <;> simp only [indicator,h,ite_true,ite_false,a,Pi.add_apply,add_zero]
      map_smul' := by
        intro c u
        apply Lp.ext
        filter_upwards [selected_ae S (c • u),selected_ae S u,Lp.coeFn_smul c u,
          Lp.coeFn_smul c (selected S u)] with x e i a b
        rw [RingHom.id_apply,b,Pi.smul_apply,i,e]
        by_cases h : x ∈ marked S <;> simp [h,a] }
    1 (selected_size S)

theorem mask_ae (x : Total) :
    ⇑(mask S x) =ᵐ[ν] (marked S).indicator (⇑x) := selected_ae S x

variable {S} {M N : ℝ} {u : Total}

def Capped (S : Set (Fin 6)) (M : ℝ) (u : Total) :=
  ∀ᵐ z ∂ν, z.2.1 ∈ S → u z ∈ Icc 0 M

theorem Capped.mask_box (d : Capped S M u) (g : 0 ≤ M) : Box M (mask S u) := by
  filter_upwards [d,mask_ae S u] with z h e
  rw [e]
  by_cases l : z ∈ marked S
  · rw [indicator_of_mem l]
    exact h l
  rw [indicator_of_notMem l]
  exact ⟨le_rfl,g⟩

theorem Box.masked (b : Box M (mask S u)) : Capped S M u := by
  filter_upwards [b,mask_ae S u] with z e d h
  rw [d,indicator_of_mem (show z ∈ marked S from h)] at e
  exact e

theorem mask_transport (m q : Fin 6 → ℝ) (pm : ∀ i, 0 < m i)
    (D H : Field) (s t : ℝ) (S : Set (Fin 6)) (u : Total) :
    mask S (transport m q pm D H 1 s t u) =
      transport m q pm D H 1 s t (mask S u) := by
  apply Lp.ext
  filter_upwards [mask_ae S (transport m q pm D H 1 s t u),
    transport_ae m q pm D H 1 s t (mask S u),
    (Species.preserves m q pm D H t s).quasiMeasurePreserving.ae (mask_ae S u),
    transport_ae m q pm D H 1 s t u] with z e f i j
  rw [e,f,Function.comp_apply,i]
  have a : Species.run m q pm D H t s z ∈ marked S ↔ z ∈ marked S := Iff.rfl
  by_cases l : z ∈ marked S
  · rw [indicator_of_mem l,indicator_of_mem (a.mpr l),j,Function.comp_apply]
  rw [indicator_of_notMem l,indicator_of_notMem (mt a.mp l)]

end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild
