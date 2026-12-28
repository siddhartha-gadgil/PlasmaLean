/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialGrossTreeCouplingGridAlgebra

/-! # Compact phase measures are determined by their scalar jet observations -/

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

variable {W D : Set Space} {y : SI.System W} {i : Fin 4} {r s t : ℝ}
variable {φ ψ θ ξ : Space → ℝ} {α β : ℝ → ℝ} {R : Measure (Tree.Path D)}
variable {τ : ℕ → ℝ} {H : Measure (ℕ → State)} {K L : ℕ → Kernel State State}
    {n m : ℕ} {u : Transition.Jet State}
variable {F : Finset Stamp} {a b c : Stamp} {P : Measure Book} {Q : Measure Marked}
variable {g : State → ℝ} {z : Book} {v w : I}

/-- Uniform approximation transfers all integrals from kinetic test
values to bounded continuous functions. -/
theorem jet_ext {A B : Measure State} [IsFiniteMeasure A] [IsFiniteMeasure B]
    {E : Set State} (k : IsCompact E) (a : ∀ᵐ z ∂A, z ∈ E) (b : ∀ᵐ z ∂B, z ∈ E)
    (c : ∀ u ∈ tests y i, Continuous u.1)
    (h : ∀ u ∈ tests y i, (∫ z, u.1 z ∂A) = ∫ z, u.1 z ∂B) : A = B := by
  have : CompactSpace E := isCompact_iff_compactSpace.mp k
  apply ext_of_forall_integral_eq_of_IsFiniteMeasure
  intro f
  have l (ε : ℝ) (d : 0 < ε) :
      dist (∫ z, f z ∂A) (∫ z, f z ∂B) ≤ ε * (A.real univ + B.real univ) := by
    obtain ⟨v,r⟩ := ContinuousMap.exists_mem_subalgebra_near_continuous_of_separatesPoints
      (algebra y i E) (algebra_separates y i E)
      (fun z => f z.val) (f.continuous.comp continuous_subtypeVal) ε d
    obtain ⟨u,m,q⟩ := v.property
    have p (M : Measure State) [IsFiniteMeasure M] (e : ∀ᵐ z ∂M, z ∈ E) :
        dist (∫ z, u.1 z ∂M) (∫ z, f z ∂M) ≤ ε * M.real univ := by
      rw [dist_eq_norm,← integral_sub (compact_int k e (c _ m)) (f.integrable M)]
      apply norm_integral_le_of_norm_le_const
      filter_upwards [e] with z t
      have j := r ⟨z,t⟩
      rw [q] at j
      exact j.le
    rw [mul_add]
    apply (dist_triangle _ (∫ z, u.1 z ∂A) _).trans
    rw [dist_comm (∫ z, f z ∂A)]
    exact add_le_add (p A a) (by rw [h u m]; exact p B b)
  have v := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜:=ℝ)).mul_const
    (A.real univ + B.real univ)
  rw [zero_mul] at v
  apply dist_eq_zero.mp
  exact le_antisymm (ge_of_tendsto v (Eventually.of_forall fun _ => l _ (by positivity))) dist_nonneg

end Kinetic

end Gross.Tree

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
