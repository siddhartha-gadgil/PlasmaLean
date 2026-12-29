/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialGrossTreeJointTimelineRecord

/-! # Joining integral balances at a single transition -/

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

namespace Kinetic.Joint
open ProbabilityTheory
open scoped ProbabilityTheory
open Rel.Kernel.Local Rel.Transfer
open Rel.Kernel.Local.Reaction (Outlet takeD takeT outlet_D outlet_T draws)
open PlasmaLean.Circular.Construction.Flow.Persist.Burn
open Planar.Kinetic

open Renewal

variable {D W : Set Space} {y z : SI.System W} {i : Fin 4} {P : Parameters} {b : Calibrated}
    {w : ℝ → Space → Mild.Cell} {κ M L : ℝ} {a : State → ℝ}
    {F : Measure Book} {U : Fin 3 → I → Enlarged → ℝ}


variable {A : PhaseMoment.Field Space} {α : Fin 6 → ℝ} {u : Mild.Cell}


-- A conversion mark groups four histories with their Wiener drivers.
set_option synthInstance.maxSize 512


open Stochastic

namespace Timeline

variable {s : FourTracks D y b P w α} {q : Helium s} {t v : I} {j : Fin 3}


variable {E : Set Outcome} {f g : Outcome → ℝ}


variable {G : Type} [NormedAddCommGroup G] [NormedSpace ℝ G]
    {x y₁ r : ℝ} {A B F₁ F₂ : ℝ → G}

/-- The prescribed flux integrates to the exact increment on every
subinterval. -/
structure Balance (A F₁ : ℝ → G) (x y₁ : ℝ) : Prop where
  integrable : IntegrableOn F₁ (Ioc x y₁)
  increment : ∀ l u : ℝ, x ≤ l → l ≤ u → u ≤ y₁ →
    A u - A l = ∫ z in Ioc l u, F₁ z

def splitAt (r : ℝ) (A B : ℝ → G) (t : ℝ) := if r < t then B t else A t

theorem Balance.transit (a : Balance A F₁ x r) (b : Balance B F₂ r y₁)
    (l : x ≤ r) (u : r ≤ y₁) (e : A r = B r) :
    Balance (splitAt r A B) (splitAt r F₁ F₂) x y₁ := by
  have p : EqOn F₁ (splitAt r F₁ F₂) (Ioc x r) :=
    fun _ h => (ite_eq_right (not_lt.mpr h.2)).symm
  have q : EqOn F₂ (splitAt r F₁ F₂) (Ioc r y₁) :=
    fun _ h => (ite_eq_left h.1).symm
  have s := a.integrable.congr_fun p measurableSet_Ioc
  have t := b.integrable.congr_fun q measurableSet_Ioc
  have c (v : ℝ) (h : v ≤ r) : splitAt r A B v = A v :=
    ite_eq_right (not_lt.mpr h)
  have d (v : ℝ) (h : r ≤ v) : splitAt r A B v = B v := by
    rcases h.eq_or_lt with k|k
    · rw [← k,c _ le_rfl,e]
    exact ite_eq_left k
  constructor
  · rw [← Ioc_union_Ioc_eq_Ioc l u]
    exact s.union t
  intro f g i j k
  by_cases h : g ≤ r
  · rw [c _ h,c _ (j.trans h),a.increment f g i j h]
    exact setIntegral_congr_fun measurableSet_Ioc (p.mono (Ioc_subset_Ioc i h))
  by_cases m : r ≤ f
  · rw [d _ (m.trans j),d _ m,b.increment f g m j k]
    exact setIntegral_congr_fun measurableSet_Ioc (q.mono (Ioc_subset_Ioc m k))
  have w := le_of_not_ge m
  have z := le_of_not_ge h
  have f₁ : Ioc f r ⊆ Ioc x r := Ioc_subset_Ioc i le_rfl
  have f₂ : Ioc r g ⊆ Ioc r y₁ := Ioc_subset_Ioc le_rfl k
  rw [d _ z,c _ w,← Ioc_union_Ioc_eq_Ioc w z,
    setIntegral_union (Ioc_disjoint_Ioc.mpr ((min_le_left ..).trans (le_max_right ..)))
      measurableSet_Ioc (s.mono_set f₁) (t.mono_set f₂),
    ← setIntegral_congr_fun measurableSet_Ioc (p.mono f₁),
    ← setIntegral_congr_fun measurableSet_Ioc (q.mono f₂),
    ← a.increment f r i w le_rfl,← b.increment r g le_rfl z k,e]
  abel

end Timeline

end Kinetic.Joint
end Gross.Tree

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
