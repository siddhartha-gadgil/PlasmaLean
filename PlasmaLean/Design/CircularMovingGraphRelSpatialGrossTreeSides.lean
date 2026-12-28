/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialGrossTreeQuiet

/-! # Finitely many disjoint disturbances force quiet one-sided intervals -/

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

theorem Packed.enlarge (p : Packed δ T n u) (q : T ⊆ U) : Packed δ U n u := by
  obtain ⟨F,w,e⟩ := p
  exact ⟨F,⟨fun v m => (w.within v m).trans q,w.separated,w.bad⟩,e⟩

theorem Packed.more (p : Packed δ T n u) (q : T ⊆ U) (k : Swing δ (Ioo a b) (path u))
    (w : Ioo a b ⊆ U) (e : Disjoint (Ioo a b) T) : Packed δ U (n+1) u := by
  obtain ⟨F,m,rfl⟩ := p
  have l : (a,b) ∉ F := by
    intro j
    obtain ⟨t,f,_⟩ := k
    exact disjoint_left.mp e f (m.within _ j f)
  refine ⟨insert (a,b) F,⟨?_,?_,?_⟩,Finset.card_insert_of_notMem l⟩
  · intro v h
    rcases Finset.mem_insert.mp h with rfl|i
    · exact w
    exact (m.within v i).trans q
  · intro v j y i n
    rcases Finset.mem_insert.mp j with rfl|r <;> rcases Finset.mem_insert.mp i with rfl|s
    · exact (n rfl).elim
    · exact e.mono_right (m.within _ s)
    · exact e.symm.mono_left (m.within _ r)
    exact m.separated _ r _ s n
  intro v h
  rcases Finset.mem_insert.mp h with rfl|i
  · exact Or.inr (Or.inr k)
  exact m.bad _ i

theorem right_packs (p : ∀ b > t, Swing δ (Ioo t b) (path u))
    (n : ℕ) (l : t < b) : Packed δ (Ioo t b) n u := by
  induction n generalizing b with
  | zero => exact packed_zero
  | succ n ih =>
    obtain ⟨x,f,r,m,k,s,g,z,w,j,o⟩ := p b l
    obtain ⟨a,c,d⟩ := exists_between (lt_min f.1 g.1)
    have y := d.trans_le (min_le_left _ _)
    have h := d.trans_le (min_le_right _ _)
    refine (ih c).more (Ioo_subset_Ioo_right (y.trans f.2).le) (a := a) (b := b) ?_
      (Ioo_subset_Ioo_left c.le) (disjoint_left.mpr fun _ v e => v.1.not_ge e.2.le)
    exact ⟨x,⟨y,f.2⟩,r,⟨y.trans k,m.2⟩,k,s,⟨h,g.2⟩,z,⟨h.trans j,w.2⟩,j,o⟩

theorem left_packs (p : ∀ a < t, Swing δ (Ioo a t) (path u))
    (n : ℕ) (l : a < t) : Packed δ (Ioo a t) n u := by
  induction n generalizing a with
  | zero => exact packed_zero
  | succ n ih =>
    obtain ⟨x,f,r,m,k,s,g,z,w,j,o⟩ := p a l
    obtain ⟨b,c,d⟩ := exists_between (max_lt m.2 w.2)
    have y := (le_max_left _ _).trans_lt c
    have h := (le_max_right _ _).trans_lt c
    refine (ih d).more (Ioo_subset_Ioo_left (m.1.trans y).le) (a := a) (b := b) ?_
      (Ioo_subset_Ioo_right d.le) (disjoint_left.mpr fun _ v e => v.2.not_ge e.1.le)
    exact ⟨x,⟨f.1,k.trans y⟩,r,⟨m.1,y⟩,k,s,⟨g.1,j.trans h⟩,z,⟨w.1,h⟩,j,o⟩

theorem quiet_both (p : ∃ n, ¬Packed δ univ n u) (t : ℝ) :
    (∃ a < t, ¬Swing δ (Ioo a t) (path u)) ∧
    (∃ b > t, ¬Swing δ (Ioo t b) (path u)) := by
  obtain ⟨n,q⟩ := p
  constructor
  · by_contra! f
    exact q ((left_packs f n (sub_one_lt t)).enlarge (subset_univ _))
  by_contra! f
  exact q ((right_packs f n (lt_add_one t)).enlarge (subset_univ _))


end Gross.Tree

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
