/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialGrossTreeSimultaneous

/-! # Local oscillation of chord velocities and lifetime endpoints -/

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

/-- A strict change between two chord velocities within an open interval.
There are no restrictions on their relative order. -/
def Swing (δ : ℝ) (U : Set ℝ) (X : ℝ → Space) : Prop :=
  ∃ t ∈ U, ∃ r ∈ U, t < r ∧ ∃ s ∈ U, ∃ z ∈ U, s < z ∧
    2*δ < ‖_root_.slope X t r - _root_.slope X s z‖

/-- Counting the two endpoints as well makes the count subadditive
under concatenation. -/
def Disturbed (δ : ℝ) (U : Set ℝ) (u : Code) : Prop :=
  beginAt u ∈ U ∨ endAt u ∈ U ∨ Swing δ U (path u)

theorem Swing.not_close (p : Swing δ U X)
    (e : ∀ t ∈ U, ∀ r ∈ U, t < r → ‖_root_.slope X t r - v‖ ≤ δ) : False := by
  obtain ⟨t,l,r,m,k,s,g,z,w,j,p⟩ := p
  have b := norm_sub_le_norm_sub_add_norm_sub (_root_.slope X t r) v (_root_.slope X s z)
  rw [norm_sub_rev v] at b
  exact p.not_ge (b.trans ((add_le_add (e t l r m k) (e s g z w j)).trans (two_mul δ).ge))

theorem Swing.not_fixed (p : Swing δ U X) (d : 0 ≤ δ)
    (e : ∀ t ∈ U, X t = v) : False := by
  apply p.not_close (v := 0)
  intro t l r m _
  simpa only [slope_def_module,e t l,e r m,sub_self,smul_zero,norm_zero] using d

theorem always_inside {c d : ℝ} (l : t ∈ Ioo a b) (k : t ∈ Icc c d)
    (p : c ∉ Ioo a b) (q : d ∉ Ioo a b) : Ioo a b ⊆ Ioo c d := by
  intro r m
  exact ⟨lt_of_not_ge fun e => p ⟨m.1.trans_le e,k.1.trans_lt l.2⟩,
    lt_of_not_ge fun e => q ⟨l.1.trans_le k.2,e.trans_lt m.2⟩⟩

theorem Swing.inside (p : Swing δ (Ioo a b) (path u)) (d : 0 ≤ δ)
    (m : Trajectory D (beginAt u) (endAt u) (path u))
    (l : beginAt u ∉ Ioo a b) (e : endAt u ∉ Ioo a b) :
    Ioo a b ⊆ Ioo (beginAt u) (endAt u) := by
  have p' := p
  obtain ⟨t,f,_⟩ := p'
  apply always_inside f _ l e
  constructor
  · by_contra! k
    apply p.not_fixed d (v := path u (beginAt u))
    intro r w
    apply m.waiting
    exact le_of_not_gt fun j => l ⟨f.1.trans k,j.trans w.2⟩
  · by_contra! k
    apply p.not_fixed d (v := path u (endAt u))
    intro r w
    apply m.removed
    exact le_of_not_gt fun j => e ⟨w.1.trans j,k.trans f.2⟩

theorem Aligned.endpoint (p : Aligned v δ u) (d : 0 ≤ δ)
    (m : Trajectory D (beginAt u) (endAt u) (path u))
    (c : Disturbed δ (Ioo a b) u) : beginAt u ∈ Ioo a b ∨ endAt u ∈ Ioo a b := by
  by_contra! z
  have k := (c.resolve_left z.1).resolve_left z.2
  have l := k.inside d m z.1 z.2
  apply k.not_close (v := v)
  intro t b r f w
  have j : t + (r - t) = r := by rw [add_comm,sub_add_cancel]
  have q := aligned_secant m p (sub_pos.mpr w) (l b).1
    (by rw [j]; exact (l f).2.le : t + (r - t) ≤ endAt u)
  simpa only [secant,slope_def_module,j] using q


end Gross.Tree

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
