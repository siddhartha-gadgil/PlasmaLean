/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialGrossTreeSides

/-! # Closing one chord endpoint and comparing nearby right chords -/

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

/-- Closing the first endpoint is essential because a one-sided
neighborhood excludes the base of a difference quotient. -/
theorem close_chord (c : Continuous X) (f : t ∈ Icc a b) (g : r ∈ Ioo a b) (w : t ≠ r)
    (e : ∀ y ∈ Ioo a b, y ≠ r → dist (_root_.slope X y r) v ≤ δ) :
    dist (_root_.slope X t r) v ≤ δ := by
  have k : ContinuousAt (fun y => _root_.slope X r y) t := by
    simp only [slope_def_module]
    exact ((continuousAt_id.sub continuousAt_const).inv₀ (sub_ne_zero.mpr w)).smul
      (c.continuousAt.sub continuousAt_const)
  have : (𝓝[Ioo a b] t).NeBot := mem_closure_iff_nhdsWithin_neBot.mp (by
    rwa [closure_Ioo (g.1.trans g.2).ne])
  rw [slope_comm X t r]
  apply le_of_tendsto ((k.continuousWithinAt (s := Ioo a b)).tendsto.dist tendsto_const_nhds)
  filter_upwards [self_mem_nhdsWithin,eventually_ne_nhdsWithin w] with y m z
  rw [slope_comm X r y]
  exact e y m z

theorem quiet_chords (p : ¬Swing δ (Ioo a b) X) (j : a < b) :
    ∃ v, ∀ t ∈ Ioo a b, ∀ r ∈ Ioo a b, t ≠ r →
      dist (_root_.slope X t r) v ≤ 2*δ := by
  obtain ⟨s,l,k⟩ := exists_between j
  obtain ⟨z,o,e⟩ := exists_between k
  refine ⟨_root_.slope X s z,?_⟩
  intro t g r f d
  rw [dist_eq_norm]
  apply le_of_not_gt
  intro b
  rcases lt_or_gt_of_ne d with x|x
  · exact p ⟨t,g,r,f,x,s,⟨l,k⟩,z,⟨l.trans o,e⟩,o,b⟩
  rw [slope_comm X t r] at b
  exact p ⟨r,f,t,g,x,s,⟨l,k⟩,z,⟨l.trans o,e⟩,o,b⟩

def Steady (X : ℝ → Space) (t : ℝ) (L : Filter ℝ) : Prop :=
  ∀ ε > 0, ∃ v, ∀ᶠ r in L, dist (_root_.slope X t r) v ≤ ε ∧
    ∀ᶠ z in 𝓝[>] r, dist (_root_.slope X r z) v ≤ ε

theorem steady_of_quiet {L : Filter ℝ} (c : Continuous X)
    (f : ∀ᶠ r in L, t ≠ r)
    (q : ∀ ε > 0, ∃ a b δ, a < b ∧ t ∈ Icc a b ∧ Ioo a b ∈ L ∧
      2*δ ≤ ε ∧ ¬Swing δ (Ioo a b) X) : Steady X t L := by
  intro ε e
  obtain ⟨a,b,δ,l,w,k,o,p⟩ := q ε e
  obtain ⟨v,m⟩ := quiet_chords p l
  refine ⟨v,?_⟩
  filter_upwards [f,k] with r j g
  refine ⟨(close_chord c w g j (fun _ h => m _ h r g)).trans o,?_⟩
  filter_upwards [Ioo_mem_nhdsGT g.2] with z h
  exact (m r g z ⟨g.1.trans h.1,h.2⟩ h.1.ne).trans o


end Gross.Tree

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
