/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialGrossTreeCouplingCovPenalty

/-! # Removing the bounded penalty by rescaling the kinetic tests -/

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

theorem change_smul (c : ℝ) (u : Transition.Jet State) (a : Stamp) (z : Book) :
    change (c • u) a z = c * change u a z := by
  simp only [change,corrected,accrual,along,Prod.smul_fst,Prod.smul_snd,
    Pi.smul_apply,smul_eq_mul,integral_const_mul]
  ring

theorem rateCov_smul (c : ℝ) (y : SI.System W) (i : Fin 4) (u : Transition.Jet State)
    (x : State) :
    rateCov y i (c • u) (c • u) x = c^2 * rateCov y i u u x := by
  simp only [rateCov,Transition.Jet.bracket,Prod.smul_snd,Pi.smul_apply,smul_eq_mul,
    Fin.sum_univ_three]
  ring

def boundedSquare (u : Transition.Jet State) (n : ℕ) (z : Book) :=
  (smoothing n ^ 2)⁻¹ * penalty (change (smoothing n • u) last z)

theorem square_limit (u : Transition.Jet State) (z : Book) :
    Tendsto (fun n => boundedSquare u n z) atTop (𝓝 (change u last z ^ 2)) := by
  let x := change u last z
  have e (n : ℕ) : boundedSquare u n z = x^2 / (1 + (smoothing n * x)^2) := by
    rw [boundedSquare,change_smul,penalty]
    have p := smoothing_pos n
    unfold x
    field_simp
  have k : Tendsto smoothing atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat
  have h := ((k.mul_const x).pow 2).const_add 1
  rw [zero_mul,zero_pow (by norm_num : 2 ≠ 0),add_zero] at h
  have b := (tendsto_const_nhds (x:=x^2)).div h one_ne_zero
  rw [div_one] at b
  exact b.congr' (Eventually.of_forall fun _ => (e _).symm)

theorem Ledger.bounded_integral (p : Ledger D y i univ P Q) (j : u ∈ tests y i) (n : ℕ) :
    Integrable (boundedSquare u n) P ∧
      (∫ z, boundedSquare u n z ∂P) ≤ ∫ z, rateCov y i u u z.2 ∂Q := by
  have k := (tests y i).smul_mem (smoothing n) j
  refine ⟨(p.penalty_int k last).const_mul _,?_⟩
  have h := p.covariance_penalty k
  simp only [rateCov_smul,integral_const_mul] at h
  rw [show boundedSquare u n = fun z =>
    (smoothing n ^ 2)⁻¹ * penalty (change (smoothing n • u) last z) from rfl,
    integral_const_mul,inv_mul_le_iff₀ (pow_pos (smoothing_pos n) _)]
  exact h

end Kinetic

end Gross.Tree

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
