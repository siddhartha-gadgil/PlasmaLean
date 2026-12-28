/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialGrossActionEnvelope

/-! # Removal of the last observation under an action budget -/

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


variable {s t : Time}

theorem reduceFee (c : IsCompact K) (ne : K.Nonempty) (endTime : ∀ z ∈ K, z.1 ≤ 10)
    (st : s < t) (g : Test) (f : Fee)
    {u : ↥(paths K) → ℝ} (a : Continuous u) (b : Past K s u)
    (h : ∀ γ : ↥(paths K), 0 < u γ + g (γ.val t) + f.cost (γ.val s) (γ.val t)) :
    ∃ v : Test, Compensated f v ∧ (∀ x ∈ K, v x ≤ g x) ∧
      ∀ γ : ↥(paths K), 0 < u γ + v (γ.val s) := by
  let : CompactSpace ↥K := isCompact_iff_compactSpace.mp c
  let : CompactSpace ↥(paths K) := isCompact_iff_compactSpace.mp (compact_paths c)
  let F (p : ↥(paths K) × ↥K) := u p.1 + g p.2.val + f.charge (p.1.val s) p.2.val
  let R (p : ↥(paths K) × ↥K) := Clock.defect (p.1.val s) p.2.val
  have aa : Continuous (fun p : ↥(paths K) × ↥K => p.1.val s) :=
    (atTime K s).continuous.comp continuous_fst
  have bb : Continuous (fun p : ↥(paths K) × ↥K => p.2.val) :=
    continuous_subtypeVal.comp continuous_snd
  have cf : Continuous F := ((a.comp continuous_fst).add (g.continuous.comp bb)).add
    (f.continuous_charge aa bb)
  have cr : Continuous R := continuous_defect aa bb
  have w (p : ↥(paths K) × ↥K) (z : R p = 0) : 0 < F p := by
    have e : Clock.defect (p.1.val s) p.2.val = 0 := z
    obtain ⟨v,k,m⟩ := Clock.append p.1 s p.2.property (defect_zero.mp z)
    have j := h v
    rw [b v p.1 k,k s le_rfl,m t st] at j
    simpa only [F,f.clear e] using j
  obtain ⟨M,l,r⟩ := penalty cf cr (fun _ => defect_nonneg _ _) w
  obtain ⟨v,p,q,e⟩ := lowerEnvelope c ne endTime f g l
  refine ⟨v,p,q,fun γ => ?_⟩
  obtain ⟨z,hz,k⟩ := e (γ.val s)
  rw [k,Fee.fare,← add_assoc,← add_assoc]
  exact r (γ,⟨z,hz⟩)

end Gross.Action

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
