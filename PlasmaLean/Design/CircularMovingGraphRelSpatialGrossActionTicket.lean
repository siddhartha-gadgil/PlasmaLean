/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialGrossActionReduce

/-! # Time splitting of the combined energy and displacement test -/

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
open Rel.Kernel Vacuum Bath.Burn.Retain MeteredRun
open scoped NNReal RealInnerProductSpace
open scoped ContDiff ENNReal

namespace Gross.Action
open scoped Interval
open Gross.Clock Gross.Cone Gross.Current

variable {K : Set (ℝ × Space)} {x y z : ℝ × Space}

variable {m : Family} {j : Bill} {s t : Time}

structure Ticket where
  a : Time
  b : Time
  order : a ≤ b
  field : Fee

def Ticket.value (i : Ticket) (γ : Time → ℝ × Space) := i.field.cost (γ i.a) (γ i.b)

def Ticket.price (i : Ticket) (j : Bill) := j.quote i.a i.b i.field

def Ticket.ends (i : Ticket) (t : Time) := i.a < t ∧ i.b = t

instance (i : Ticket) (t : Time) : Decidable (i.ends t) := by unfold Ticket.ends; infer_instance

def Ticket.clip (i : Ticket) (s : Time) : Ticket :=
  ⟨min i.a s,min i.b s,min_le_min i.order le_rfl,i.field⟩

def Ticket.in_grid (i : Ticket) (S : Finset Time) := i.a ∈ S ∧ i.b ∈ S

theorem Prices.self (p : Prices K m j) (t : Time) (f : Fee) : j.quote t t f = 0 := by
  have k := p.increments t t t le_rfl le_rfl f
  linarith

theorem Ticket.split (i : Ticket) (p : Prices K m j)
    (l : s < t) (a : i.a ≤ s ∨ i.a = t) (b : i.b ≤ s ∨ i.b = t)
    (γ : ↥(paths K)) :
    let v := i.clip s
    (if i.ends t then
      i.value γ.val ≤ v.value γ.val + i.field.cost (γ.val s) (γ.val t) ∧
      i.price j = v.price j + j.quote s t i.field
    else i.value γ.val = v.value γ.val ∧ i.price j = v.price j) := by
  intro v
  have ab := i.order
  rcases b with hb|hb
  · rw [ite_eq_right (fun k : i.ends t => l.not_ge (k.2 ▸ hb))]
    simp only [value,price,v,clip,min_eq_left (ab.trans hb),min_eq_left hb,and_self]
  rcases a with ha|ha
  · rw [ite_eq_left (show i.ends t from ⟨ha.trans_lt l,hb⟩)]
    simp only [value,price,v,clip,hb,min_eq_left ha,min_eq_right l.le]
    exact ⟨Fee.split _ (γ.property.2 _ _ ha) (γ.property.2 _ _ l.le),
      p.increments _ _ _ ha l.le _⟩
  rw [ite_eq_right (fun k : i.ends t => ha.not_lt k.1)]
  simp only [value,price,v,clip,ha,hb,Fee.self,p.self,and_self]

theorem Ticket.mem_clip {S : Finset Time} (i : Ticket)
    (k : s ∈ S) (hs : ∀ u ∈ S, u ≤ s) (st : s < t)
    (a : i.in_grid (insert t S)) : (i.clip s).in_grid S := by
  have g (x : Time) (hx : x ∈ insert t S) : min x s ∈ S := by
    rcases Finset.mem_insert.mp hx with rfl|h
    · rwa [min_eq_right st.le]
    rwa [min_eq_left (hs _ h)]
  exact ⟨g _ a.1,g _ a.2⟩

end Gross.Action

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
