/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialGrossTreeCouplingLiftMax

/-! # A subsequence with summably small uniform path differences -/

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

namespace Kinetic

open ProbabilityTheory
open scoped ProbabilityTheory

namespace Stochastic

variable {Ω Z : Type} {mΩ : MeasurableSpace Ω} {mZ : MeasurableSpace Z}
    {ℱ : Filtration I mΩ} {μ : Measure Ω} {v w s t : I}
    {X Y U V : I → Ω → ℝ} {f h : Ω → ℝ} {g k : Z → ℝ}
variable {ρ : TimeLaw μ Z} {E : Set Ω}

variable {A : ℕ → I → Ω → ℝ}

theorem CauchySquare.subsequence [IsFiniteMeasure μ] (d : CauchySquare μ A)
    (p : ∀ n, SquareMartingale ℱ μ (A n)) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∀ᵐ z ∂μ, ∀ᶠ k in atTop, ∀ v,
      dist (A (φ k) v z) (A (φ (k+1)) v z) ≤ (2:ℝ)⁻¹ ^ k := by
  let ε (k : ℕ) : ℝ≥0 := 2⁻¹ ^ k
  let S (k a b : ℕ) := {z | ∃ v, (ε k:ℝ) < dist (A a v z) (A b v z)}
  have f (k : ℕ) : ∀ᶠ a in atTop, ∀ b, a ≤ b → μ (S k a b) < 2⁻¹ ^ k := by
    have h := (d.path p (ε:=ε k) (by unfold ε; positivity)).eventually (gt_mem_nhds
      (show 0 < (2:ℝ≥0∞)⁻¹ ^ k from
        pos_iff_ne_zero.mpr (pow_ne_zero k (ENNReal.inv_ne_zero.mpr (by norm_num)))))
    obtain ⟨u,l⟩ := eventually_atTop.mp h
    filter_upwards [eventually_ge_atTop (max u.1 u.2)] with a e b c
    exact l (a,b) ⟨(le_max_left ..).trans e,((le_max_right ..).trans e).trans c⟩
  obtain ⟨φ,s,h⟩ := diagonal_selection f
  refine ⟨φ,s,?_⟩
  have l : ∑' k, μ (S k (φ k) (φ (k+1))) ≠ ⊤ := by
    apply ne_of_lt
    apply lt_of_le_of_lt (tsum_le_tsum (g:=fun k => 2⁻¹ ^ k)
      (fun k => (h k _ (s.monotone (Nat.le_succ k))).le))
    rw [ENNReal.tsum_geometric_two]
    norm_num
  filter_upwards [ae_eventually_notMem l] with z a
  filter_upwards [a] with k b v
  have e : dist (A (φ k) v z) (A (φ (k+1)) v z) ≤ (ε k:ℝ) :=
    le_of_not_gt fun m => b ⟨v,m⟩
  simpa [ε] using e

end Stochastic

end Kinetic

end Gross.Tree

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
