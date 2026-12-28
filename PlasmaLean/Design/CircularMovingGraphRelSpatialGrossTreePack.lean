/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialGrossTreeLocal

/-! # Disjoint disturbed intervals give lower semicontinuous counts -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
open Bath.Burn Bath.Burn.Rel Rel.Mild CoilControl
open Rel.Kernel.Local.Reaction (Parameters)
open Rel.Transfer (Sensors)
open Fields MeasureTheory Set Filter Topology Metric Flight Flight.Species
open Pulse Cuts PhaseData
open Burn.Operating hiding I Layer SpatialLedger SpatialErrors


open Spatial Stress Forms Contract Design.RationalStellarator PolynomialField
open Rel.Kernel hiding left right
open Vacuum Bath.Burn.Retain MeteredRun
open scoped NNReal RealInnerProductSpace
open scoped ContDiff ENNReal

namespace Gross.Tree
open scoped Interval
open Gross.Clock Gross.Cone Gross.Current Gross.Action Gross.Marks Gross.Windows Gross.Join Gross.Splice
open Cuts.PhaseMoment

variable {W D : Set Space} {i : Fin 4} {w : Space → ℝ}
    {t : ℝ} {x v : Space} {δ : ℝ} {y : SI.System W}
variable {S : Finset Space} {h : Space → ℝ} {g : Space → Space → ℝ}
variable {μ ν : Measure Code} {P : Measure Stack} {u : Code} {H : Stack}
variable {n : ℕ}
variable {a b r s z : ℝ} {U T : Set ℝ} {X : ℝ → Space}
variable {F G : Finset (ℝ × ℝ)} {cap : ℕ}

def spanOf (p : ℝ × ℝ) := Ioo p.1 p.2

structure Pack (δ : ℝ) (T : Set ℝ) (u : Code) (F : Finset (ℝ × ℝ)) : Prop where
  within : ∀ p ∈ F, spanOf p ⊆ T
  separated : ∀ p ∈ F, ∀ q ∈ F, p ≠ q → Disjoint (spanOf p) (spanOf q)
  bad : ∀ p ∈ F, Disturbed δ (spanOf p) u

def Packed (δ : ℝ) (T : Set ℝ) (k : ℕ) (u : Code) : Prop :=
  ∃ F, Pack δ T u F ∧ F.card = k

theorem packed_zero : Packed δ T 0 u :=
  ⟨∅,⟨by simp, by simp, by simp⟩,rfl⟩

theorem Pack.restrict (p : Pack δ T u F) (k : G ⊆ F) : Pack δ T u G :=
  ⟨fun a l => p.within a (k l),
    fun a l b e => p.separated a (k l) b (k e),fun a l => p.bad a (k l)⟩

theorem Packed.mono {m : ℕ} (p : Packed δ T n u) (l : m ≤ n) : Packed δ T m u := by
  obtain ⟨F,q,rfl⟩ := p
  obtain ⟨G,k,v⟩ := Finset.exists_subset_card_eq l
  exact ⟨G,q.restrict k,v⟩

theorem packed_open (δ : ℝ) (T : Set ℝ) (n : ℕ) :
    IsOpen {u : Code | Packed δ T n u} := by
  apply isOpen_iff_mem_nhds.mpr
  rintro u ⟨F,k,rfl⟩
  have z : ∀ᶠ w in 𝓝 u, ∀ p ∈ F, Disturbed δ (spanOf p) w :=
    (F.eventually_all).mpr fun p l => (disturbed_open δ p.1 p.2).mem_nhds (k.bad p l)
  exact z.mono fun _ r => ⟨F,⟨k.within,k.separated,r⟩,rfl⟩

open Classical
def packCount (δ : ℝ) (T : Set ℝ) (cap : ℕ) (u : Code) : ℕ :=
  Nat.findGreatest (fun k => Packed δ T k u) cap

theorem packCount_bounded : packCount δ T cap u ≤ cap := by
  unfold packCount
  apply Nat.findGreatest_le

theorem packCount_attained : Packed δ T (packCount δ T cap u) u := by
  unfold packCount
  exact Nat.findGreatest_spec (P := fun k => Packed δ T k u) (Nat.zero_le cap) packed_zero

theorem le_packCount_iff : n ≤ packCount δ T cap u ↔ n ≤ cap ∧ Packed δ T n u := by
  constructor
  · exact fun l => ⟨l.trans packCount_bounded,packCount_attained.mono l⟩
  rintro ⟨l,p⟩
  unfold packCount
  exact Nat.le_findGreatest l p

theorem packCount_meas (δ : ℝ) (T : Set ℝ) (cap : ℕ) : Measurable (packCount δ T cap) := by
  apply measurable_of_Ici
  intro n
  change MeasurableSet {x | n ≤ packCount δ T cap x}
  by_cases e : n ≤ cap
  · simpa only [le_packCount_iff,e,true_and] using
      (packed_open δ T n).measurableSet
  · simp only [le_packCount_iff,e,false_and,ofPred_false,MeasurableSet.empty]


end Gross.Tree

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
