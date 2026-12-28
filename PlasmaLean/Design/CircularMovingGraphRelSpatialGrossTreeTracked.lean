/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialGrossTreeTiming

/-! # Tracking all endpoint budgets through the refining sequence -/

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
variable {N : ℕ → FiniteMeasure Code} {Q : FiniteMeasure Code}
    {a : Schedule} {L : Filter ℕ}

structure Tracked (a : Schedule) (D : Set Space) (y : SI.System W) (i : Fin 4)
    (j n : ℕ) (h : Space → ℝ) (μ : Measure Code) : Prop extends Prepared a D y i j n h μ where
  counting : ∀ k < n, CountBound (a.radius (j+k)) μ (timing a D y i k j h)

theorem refineCount (a : Schedule) (l : Enclosed D y i) (j n : ℕ)
    (m : ContDiff ℝ ∞ h) (b : ∀ p, 0 ≤ h p) :
    ∃ μ, Tracked a D y i j n h μ := by
  induction n generalizing j h with
  | zero =>
    obtain ⟨μ,e⟩ := leaf l m b
    exact ⟨μ,⟨e,fun _ k => False.elim (Nat.not_lt_zero _ k)⟩,
      fun _ k => False.elim (Nat.not_lt_zero _ k)⟩
  | succ n ih =>
    have z : Windows.Resolution i (a.radius j) (a.centers j) h (child a i j h) :=
      (a.covers j).resolve (a.positive j) i m b
    choose M r using fun v : a.centers j =>
      ih (j+1) (z.smooth v v.property) (z.nonneg v v.property)
    have q : Family D y i (a.radius j) h (child a i j h) M :=
      ⟨z,fun v => (r v).toBasic⟩
    obtain ⟨P,w⟩ := q.assemble
    refine ⟨P.map flatten,⟨q.merge w,?_⟩,?_⟩
    · rintro (_|k) p
      · rw [budget,Nat.add_zero]
        exact q.immediate w (a.positive j)
      rw [budget,show j+(k+1)=j+1+k by omega]
      exact q.inherit w (fun v => (r v).estimates k (Nat.lt_of_succ_lt_succ p))
    rintro (_|k) p
    · rw [timing,Nat.add_zero]
      exact q.count_immediate w (a.positive j).le
    rw [timing,show j+(k+1)=j+1+k by omega]
    exact q.count_join w (a.positive _).le
      (fun v => (r v).counting k (Nat.lt_of_succ_lt_succ p))

structure TrackedLimit (a : Schedule) (D : Set Space) (y : SI.System W) (i : Fin 4)
    (h : Space → ℝ) (N : ℕ → FiniteMeasure Code) (L : Filter ℕ) (Q : FiniteMeasure Code) :
    Prop extends Sequence a D y i h N L Q where
  tracked : ∀ n, Tracked a D y i 0 n h (N n : Measure Code)

theorem trackCluster (a : Schedule) (l : Enclosed D y i)
    (m : ContDiff ℝ ∞ h) (b : ∀ p, 0 ≤ h p) :
    ∃ N L Q, L.NeBot ∧ TrackedLimit a D y i h N L Q := by
  choose ν r using fun n => refineCount a l 0 n m b
  let N (n : ℕ) : FiniteMeasure Code := ⟨ν n,(r n).finite⟩
  let e := Ultrafilter.of (atTop : Filter ℕ)
  let C := (Splice.starts D y i h univ).toNNReal
  obtain ⟨_,_,w⟩ := l.data m b
  have u : ∀ n, N n ∈ bounded D C := fun n => in_bounded (r n).toBasic
  have z : (e.map N : Filter (FiniteMeasure Code)) ≤ 𝓟 (bounded D C) :=
    Filter.le_principal_iff.mpr (Filter.mem_map.mpr (univ_mem' u))
  obtain ⟨Q,k,j⟩ := (bounded_compact w.region.reg C).ultrafilter_le_nhds (e.map N) z
  refine ⟨N,e,Q,inferInstance,⟨fun n => (r n).toPrepared,Ultrafilter.of_le _,j,?_⟩,r⟩
  have t : ∀ᵐ u ∂(Q : Measure Code), Splice.causal D u :=
    ae_iff.mpr ((Q.null_iff_toMeasure_null _).mp k.2)
  exact t.mono fun _ z => Splice.causal_iff.mp z


end Gross.Tree

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
