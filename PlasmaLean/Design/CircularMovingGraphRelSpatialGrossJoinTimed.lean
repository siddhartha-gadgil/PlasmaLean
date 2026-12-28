/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialGrossJoinChord

/-! # One deterministic family of time intervals for all observed histories up to a null set -/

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

namespace Gross.Splice
open scoped Interval
open Gross.Clock Gross.Cone Gross.Current Gross.Action Gross.Marks Gross.Windows Gross.Join
open Cuts.PhaseMoment

open scoped ProbabilityTheory
variable {W D : Set Space} {i : Fin 4} {y : SI.System W} {h : Space → ℝ}
variable {T : ℕ → Finset Space} {d : ℕ → ℝ} {g : ℕ → Space → Space → ℝ}
variable {a : ∀ j, ∀ v : T j, Segments D y i (g j v) v (d j)}
    {P : ∀ j, Measure (Route (T j))} {f : ∀ j, Frame → Route (T j)}
variable {t : ℝ} {r : ℕ → ℝ}

/-- At a prescribed instant, positions over short time intervals resolve
the mark. The radius depends on resolution and the instant, independently
of the sampled position, momentum and history. -/
structure Timed (h : Space → ℝ)
    (a : ∀ j, ∀ v : T j, Segments D y i (g j v) v (d j))
    (P : ∀ j, Measure (Route (T j))) (t : ℝ) (f : ∀ j, Frame → Route (T j))
    (r : ℕ → ℝ) : Prop where
  laws : ∀ j, Draws h (a j) (P j) t (f j)
  positive : ∀ j, 0 < r j
  shrinking : Tendsto r atTop (𝓝 0)
  exceptions : ∀ j, frame D y i h t {z | radius t (f j z) ≤ r j} ≤ (2⁻¹ : ℝ≥0∞)^j
  simultaneous : ∀ᵐ z ∂frame D y i h t,
    (∀ j, trace (f j z) t = z.1.1 ∧ LocalMotion D (d j) t (f j z) z.1.2) ∧
    ∀ᶠ j in atTop, Chords (d j) t (r j) (f j z) z.1.2

theorem timed (c : ∀ j, Cover (T j) (d j)) (q : ∀ j, Paired h (a j) (P j)) (k : t ∈ I) :
    ∃ f r, Timed h a P t f r := by
  let u (j : ℕ) : Nonempty (T j) := cover_nonempty (c j)
  choose f b using fun j => (q j).draws k
  let := (b 0).finite
  obtain ⟨r,l,v,w,p⟩ := radii (b:=fun j z => radius t (f j z))
    (fun j => (radius_meas _).comp (b j).joint) (fun j => (b j).chords.mono fun _ z => z.1)
  refine ⟨f,r,b,l,v,w,?_⟩
  filter_upwards [ae_all_iff.mpr (fun j => (b j).through.and (b j).local),
    ae_all_iff.mpr (fun j => (b j).chords),p] with z y e s
  exact ⟨y,s.mono (fun j hj => (e j).2 _ hj.le)⟩

def Spans (t : ℝ) (r s u : ℕ → ℝ) :=
  ∀ j, s j ∈ I ∧ |s j-t| ≤ r j ∧ u j ∈ I ∧ |u j-t| ≤ r j ∧ s j < u j

theorem Timed.secants (w : Timed h a P t f r) (k : Tendsto d atTop (𝓝 0)) :
    ∀ᵐ z ∂frame D y i h t, ∀ s u, Spans t r s u →
      Tendsto (fun j => chord (f j z) (s j) (u j)) atTop (𝓝 (transportVelocity z.1.2)) := by
  filter_upwards [w.simultaneous] with z b
  intro s u l
  have v : Tendsto (fun j => 2*d j) atTop (𝓝 0) := by simpa using k.const_mul 2
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  apply squeeze_zero' (Eventually.of_forall (fun _ => norm_nonneg _)) _ v
  filter_upwards [b.2] with j y
  obtain ⟨i,n,o,p,x⟩ := l j
  exact (y _ i n _ o p x).2.2

end Gross.Splice

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
