/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialGrossTreeCouplingCovRate

/-! # First-moment control of the bounded penalty by the prescribed covariance -/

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

namespace Ledger
variable (p : Ledger D y i univ P Q)
include p

theorem covariance_mesh (j : u ∈ tests y i)
    (n : ℕ) :
    (∫ z, penalty (change u last z) ∂P) ≤ (∫ z, defect u n z ∂Q) +
      ∫ z, rateCov y i u u z.2 ∂Q := by
  let q := fun z : Marked => defect u n z + rateCov y i u u z.2
  have m : Integrable q Q := (p.defect_int j n).add (p.rate_marked j j)
  have h (k : ℕ) (e : k ≤ 10*(n+1)) :
      (∫ z, penalty (change u (tick n k) z) ∂P) ≤
        ∫ z in during 0 (instant (tick n k)), q z ∂Q := by
    induction k with
    | zero =>
      have v : tick n 0 = first := le_antisymm (instant_le.mp (by simp)) (first_le _)
      simp [v,change,penalty,during]
    | succ k ih =>
      have v : 0 ≤ instant (tick n k) := (tick n k).property.1
      have w := (tick_step (j:=k) e).1
      have t := p.penalty_cost j w
      rw [during_add m v (instant_le.mpr w)]
      apply le_trans (le_add_of_sub_left_le t)
      apply add_le_add (ih (Nat.le_of_succ_le e))
      apply le_of_eq
      apply setIntegral_congr_fun (measurable_during _ _)
      intro z r
      dsimp only [squareRate,q,rateCov]
      rw [defect,predicted_eq e z r,
        discrepancy_eq,preceding_eq e r,following_eq e r]
      ring
  have k := h _ le_rfl
  have r : tick n (10*(n+1)) = last := le_antisymm (le_last _) (instant_le.mp (by simp))
  rw [tick_end,r,Measure.restrict_eq_self_of_ae_mem p.time] at k
  rw [← integral_add (p.defect_int j n) (p.rate_marked j j)]
  exact k


/-- No second moment of the force is used in this bound. -/
theorem covariance_penalty (j : u ∈ tests y i) :
    (∫ z, penalty (change u last z) ∂P) ≤ ∫ z, rateCov y i u u z.2 ∂Q := by
  have t := (p.defect_limit j).add_const (∫ z, rateCov y i u u z.2 ∂Q)
  rw [zero_add] at t
  exact ge_of_tendsto' t (fun _ => p.covariance_mesh j _)

end Ledger

end Kinetic

end Gross.Tree

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
