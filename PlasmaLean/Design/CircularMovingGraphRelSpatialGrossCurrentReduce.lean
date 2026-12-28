/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialGrossCurrentEnvelope

/-! # Collapsing the last observation with a vector current cost -/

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

namespace Gross.Current
open scoped Interval
open Gross.Clock Gross.Cone

variable {K : Set (ℝ × Space)} {x y z : ℝ × Space}



variable {Y : Type} [TopologicalSpace Y] {p q : Y → ℝ × Space}

theorem continuous_defect (a : Continuous p) (b : Continuous q) :
    Continuous (fun u => Clock.defect (p u) (q u)) :=
  continuous_const.max ((a.snd.dist b.snd).sub (continuous_const.mul (b.fst.sub a.fst)))

theorem continuous_work (f : Field) (a : Continuous p) (b : Continuous q) :
    Continuous (fun u => work f (p u) (q u)) :=
  (f.v.continuous.comp a.snd).inner (b.snd.sub a.snd)

theorem continuous_square (f : Field) (a : Continuous p) (b : Continuous q) :
    Continuous (fun u => square f (p u) (q u)) :=
  continuous_const.mul ((continuous_const.mul (b.fst.sub a.fst)).pow 2)

theorem continuous_cost (f : Field) (a : Continuous p) (b : Continuous q) :
    Continuous (fun u => cost f (p u) (q u)) :=
  (continuous_work f a b).sub (continuous_square f a b)

theorem continuous_charge (f : Field) (a : Continuous p) (b : Continuous q) :
    Continuous (fun u => charge f (p u) (q u)) :=
  (continuous_cost f a b).add ((continuous_const.mul
    (continuous_const.sub (continuous_const.mul (b.fst.sub a.fst)))).mul
      (continuous_defect a b))

variable {s t : Time}

def Past (K : Set (ℝ × Space)) (s : Time) (g : ↥(paths K) → ℝ) :=
  ∀ γ δ : ↥(paths K), (∀ u, u ≤ s → γ.val u = δ.val u) → g γ = g δ

theorem reduce (c : IsCompact K) (ne : K.Nonempty) (endTime : ∀ z ∈ K, z.1 ≤ 10)
    (st : s < t) (g : Test) (f : Field)
    {u : ↥(paths K) → ℝ} (a : Continuous u) (b : Past K s u)
    (h : ∀ γ : ↥(paths K), 0 < u γ + g (γ.val t) + cost f (γ.val s) (γ.val t)) :
    ∃ v : Test, Compensates f v ∧ (∀ x ∈ K, v x ≤ g x) ∧
      ∀ γ : ↥(paths K), 0 < u γ + v (γ.val s) := by
  let : CompactSpace ↥K := isCompact_iff_compactSpace.mp c
  let : CompactSpace ↥(paths K) := isCompact_iff_compactSpace.mp (compact_paths c)
  let F (p : ↥(paths K) × ↥K) := u p.1 + g p.2.val + charge f (p.1.val s) p.2.val
  let R (p : ↥(paths K) × ↥K) := Clock.defect (p.1.val s) p.2.val
  have aa : Continuous (fun p : ↥(paths K) × ↥K => p.1.val s) :=
    (atTime K s).continuous.comp continuous_fst
  have bb : Continuous (fun p : ↥(paths K) × ↥K => p.2.val) :=
    continuous_subtypeVal.comp continuous_snd
  have cf : Continuous F := ((a.comp continuous_fst).add (g.continuous.comp bb)).add
    (continuous_charge f aa bb)
  have cr : Continuous R := continuous_defect aa bb
  have w (p : ↥(paths K) × ↥K) (z : R p = 0) : 0 < F p := by
    have e : Clock.defect (p.1.val s) p.2.val = 0 := z
    obtain ⟨v,k,m⟩ := Clock.append p.1 s p.2.property (defect_zero.mp z)
    have j := h v
    rw [b v p.1 k,k s le_rfl,m t st] at j
    simpa only [F,charge,e,mul_zero,add_zero] using j
  obtain ⟨M,l,r⟩ := penalty cf cr (fun _ => defect_nonneg _ _) w
  obtain ⟨v,p,q,e⟩ := envelope c ne endTime f g l
  refine ⟨v,p,q,fun γ => ?_⟩
  obtain ⟨z,hz,k⟩ := e (γ.val s)
  rw [k,fare,← add_assoc,← add_assoc]
  exact r (γ,⟨z,hz⟩)

abbrev Functional := Time → Time → C(Space,Space) →ₗ[ℝ] ℝ

/-- Scalar order and its sharp refinement against all compensated
vector tests. The current cost is additive over time intervals. -/
structure Priced (K : Set (ℝ × Space)) (m : Family) (j : Functional) : Prop where
  base : Clock.Ordered K m
  time : ∀ z ∈ K, z.1 ≤ 10
  increments : ∀ s u t, s ≤ u → u ≤ t → ∀ f, j s t f = j s u f + j u t f
  pays : ∀ s t, s ≤ t → ∀ (f : Field) (g : Test), Compensates f g →
    m s g ≤ m t g + j s t f.v

end Gross.Current

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
