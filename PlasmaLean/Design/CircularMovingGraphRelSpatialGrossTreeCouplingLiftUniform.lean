/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialGrossTreeCouplingLiftSubsequence

/-! # An adapted continuous realization of the uniform path limit -/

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

theorem uniform_limit (F : ℕ → I → ℝ) (h : ∀ n, Continuous (F n))
    (k : ∀ᶠ n in atTop, ∀ v, dist (F n v) (F (n+1) v) ≤ (2:ℝ)⁻¹ ^ n) :
    Continuous (fun v => limUnder atTop (fun n => F n v)) ∧
      TendstoUniformly F (fun v => limUnder atTop (fun n => F n v)) atTop := by
  have : CompactSpace I := isCompact_iff_compactSpace.mp isCompact_Icc
  let G (n : ℕ) : C(I,ℝ) := ⟨F n,h n⟩
  obtain ⟨N,m⟩ := eventually_atTop.mp k
  have d : CauchySeq (fun n => G (n+N)) := by
    apply cauchySeq_of_le_geometric (2⁻¹:ℝ) ((2:ℝ)⁻¹ ^ N) (by norm_num)
    intro n
    rw [Nat.add_right_comm n 1 N,← pow_add,add_comm N n]
    exact (ContinuousMap.dist_le (by positivity)).mpr (m _ (Nat.le_add_left ..))
  obtain ⟨f,a⟩ := cauchySeq_tendsto_of_complete d
  have b : Tendsto G atTop (𝓝 f) := (tendsto_add_atTop_iff_nat N).mp a
  have t : TendstoUniformly F f atTop := ContinuousMap.tendsto_iff_tendstoUniformly.mp b
  have e : (fun v => limUnder atTop (fun n => F n v)) = ⇑f :=
    funext fun v => (t.tendsto_at v).limUnder_eq
  rw [e]
  exact ⟨f.continuous,t⟩

variable {A : ℕ → I → Ω → ℝ}

theorem CauchySquare.realization [IsFiniteMeasure μ] (d : CauchySquare μ A)
    (p : ∀ n, SquareMartingale ℱ μ (A n)) :
    ∃ (X : I → Ω → ℝ) (φ : ℕ → ℕ), StrictMono φ ∧ StronglyAdapted ℱ X ∧
      ∀ᵐ z ∂μ, Continuous (fun v => X v z) ∧
        TendstoUniformly (fun n v => A (φ n) v z) (fun v => X v z) atTop := by
  obtain ⟨φ,l,h⟩ := d.subsequence p
  refine ⟨fun v z => limUnder atTop (fun n => A (φ n) v z),φ,l,?_,?_⟩
  · intro v
    apply @StronglyMeasurable.limUnder ℕ Ω ℝ (ℱ v) _ (l:=atTop) (f:=fun n => A (φ n) v)
    all_goals first | exact fun n => (p (φ n)).adapted.stronglyAdapted v | infer_instance
  filter_upwards [h,ae_all_iff.mpr fun n => (p n).continuous] with z a c
  exact uniform_limit _ (fun n => c (φ n)) a

end Stochastic

end Kinetic

end Gross.Tree

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
