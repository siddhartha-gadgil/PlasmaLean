/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialGrossClockPaths

/-! # Elimination of one observation time by a future envelope -/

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

namespace Gross.Clock
open scoped Interval
open Gross.Cone

variable {K : Set (ℝ × Space)} {x y z : ℝ × Space}


variable {s t : Time}

/-- Collapse the last two observation times to one. The compensated
payment remains positive on all histories, with a nonincreasing
expected cost for ordered marginal data. -/
theorem reduce (c : IsCompact K) (ne : K.Nonempty)
    (S : Finset Time) (hs : ∀ i ∈ S, i ≤ s) (st : s < t)
    (f : Time → Test) (g : Test)
    (h : ∀ γ : ↥(paths K), 0 < (∑ i ∈ S, f i (γ.val i)) + g (γ.val t)) :
    ∃ v : Test, Growing v ∧ (∀ x ∈ K, v x ≤ g x) ∧
      ∀ γ : ↥(paths K), 0 < (∑ i ∈ S, f i (γ.val i)) + v (γ.val s) := by
  let : CompactSpace ↥K := isCompact_iff_compactSpace.mp c
  let : CompactSpace ↥(paths K) := isCompact_iff_compactSpace.mp (compact_paths c)
  let Y := ↥(paths K) × ↥K
  let F (p : Y) := (∑ i ∈ S, f i (p.1.val i)) + g p.2.val
  let R (p : Y) := defect (p.1.val s) p.2.val
  have cf : Continuous F := by
    unfold F
    exact (continuous_finsetSum _ (fun i _ => (f i).continuous.comp
      ((atTime K i).continuous.comp continuous_fst))).add
      (g.continuous.comp (continuous_subtypeVal.comp continuous_snd))
  have cr : Continuous R := by
    have u : Continuous (fun p : Y => p.1.val s) := (atTime K s).continuous.comp continuous_fst
    have z : Continuous (fun p : Y => p.2.val) := continuous_subtypeVal.comp continuous_snd
    exact continuous_const.max ((u.snd.dist z.snd).sub (continuous_const.mul (z.fst.sub u.fst)))
  have a (p : Y) (z : R p = 0) : 0 < F p := by
    obtain ⟨w,k,m⟩ := append p.1 s p.2.property (defect_zero.mp z)
    have eq : ∑ i ∈ S, f i (w.val i) = ∑ i ∈ S, f i (p.1.val i) :=
      Finset.sum_congr rfl (fun i hi => congrArg (f i) (k i (hs i hi)))
    simpa only [eq,m _ st] using h w
  obtain ⟨L,l,r⟩ := penalty cf cr (fun p => defect_nonneg _ _) a
  obtain ⟨v,vg,vl,e⟩ := envelope c ne g l
  refine ⟨v,vg,vl,?_⟩
  intro γ
  obtain ⟨y,hy,k⟩ := e (γ.val s)
  rw [k,← add_assoc]
  exact r (γ,⟨y,hy⟩)

end Gross.Clock

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
