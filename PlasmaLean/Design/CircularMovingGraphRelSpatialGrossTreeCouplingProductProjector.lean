/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialGrossTreeCouplingProductRead

/-! # Bounded regularized observations of the angular projector -/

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
variable {u' : Transition.Jet State} {V : Set Book}
variable {f h X Y : Book → ℝ} {A B : Fin 3 → Marked → ℝ}
    {G : Fin 3 → State → ℝ} {a' : I}
variable {κ : ℝ} {q : Space} {j k l : Fin 3} {x : State}

open Stochastic

theorem tangent_norm (κ : ℝ) (q : Space) (j k : Fin 3) :
    ‖tangentPart κ q j k‖ ≤ 1 := by
  have a : tangentPart κ q j k * tangentPart κ q j k ≤ tangentPart κ q j j :=
    (Finset.single_le_sum (f:=fun l => tangentPart κ q j l * tangentPart κ q j l)
      (fun _ _ => mul_self_nonneg _) (Finset.mem_univ k)).trans_eq (tangent_product κ q j j)
  have b : tangentPart κ q j j ≤ 1 := by
    unfold tangentPart
    split
    · simp only [ite_true]
      exact sub_le_self _ (div_nonneg (mul_self_nonneg _) (sq_nonneg _))
    exact zero_le_one
  apply (sq_le_sq₀ (norm_nonneg _) zero_le_one).mp
  simpa [Real.norm_eq_abs,sq_abs,pow_two] using a.trans b

theorem tangent_meas (κ : ℝ) (j k : Fin 3) :
    Measurable (fun q => tangentPart κ q j k) := by
  unfold tangentPart
  apply Measurable.ite
  · exact (MeasurableSet.const _).inter (measurableSet_singleton _).compl
  · fun_prop
  exact measurable_const

theorem tangent_continuous (κ : ℝ) (j k : Fin 3) (h : q ≠ 0) :
    ContinuousAt (fun p => tangentPart κ p j k) q := by
  by_cases a : 0 < κ
  · have c : ContinuousAt (fun p : Space =>
        (if j = k then 1 else 0) - p j * p k / ‖p‖^2) q := by
      apply ContinuousAt.sub continuousAt_const
      exact (((EuclideanSpace.proj (𝕜:=ℝ) j).continuous.continuousAt).mul
        ((EuclideanSpace.proj (𝕜:=ℝ) k).continuous.continuousAt)).div
        (continuous_norm.continuousAt.pow 2) (pow_ne_zero 2 (norm_ne_zero_iff.mpr h))
    apply c.congr
    filter_upwards [eventually_ne_nhds h] with p b
    simp [tangentPart,a,b]
  simp [tangentPart,a,continuousAt_const]

def observedProjection (κ M : ℝ) (j k : Fin 3) (n : ℕ) (x : State) :=
  if |M| * (1 / ((n:ℝ)+1)) < ‖x.2.2‖ then tangentPart κ x.2.2 j k else 0

theorem observedProjection_meas (κ M : ℝ) (j k : Fin 3) (n : ℕ) :
    Measurable (observedProjection κ M j k n) :=
  Measurable.ite (measurableSet_lt measurable_const (measurable_snd.comp measurable_snd).norm)
    ((tangent_meas κ j k).comp (measurable_snd.comp measurable_snd)) measurable_const

theorem observedProjection_norm (κ M : ℝ) (j k : Fin 3) (n : ℕ) (x : State) :
    ‖observedProjection κ M j k n x‖ ≤ 1 := by
  unfold observedProjection
  split
  · exact tangent_norm ..
  simp

end Kinetic

end Gross.Tree

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
