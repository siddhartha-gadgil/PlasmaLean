/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialGrossTreeCouplingPathDefect

/-! # The compensated observable with zero angular variation is constant -/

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

namespace Ledger
variable (p : Ledger D y i univ P Q)
include p

theorem penalty_mesh (j : u ∈ tests y i)
    (l : ∀ x, Transition.Jet.bracket (frequency y i) u u x = 0) (n : ℕ) :
    (∫ z, penalty (change u last z) ∂P) ≤ ∫ z, defect u n z ∂Q := by
  have m := p.defect_int j n
  have h (k : ℕ) (e : k ≤ 10*(n+1)) :
      (∫ z, penalty (change u (tick n k) z) ∂P) ≤
        ∫ z in during 0 (instant (tick n k)), defect u n z ∂Q := by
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
      dsimp only [squareRate]
      rw [l,mul_zero,add_zero,defect,predicted_eq e z r,
        discrepancy_eq,preceding_eq e r,following_eq e r]
  have k := h _ le_rfl
  have r : tick n (10*(n+1)) = last := le_antisymm (le_last _) (instant_le.mp (by simp))
  rwa [tick_end,r,Measure.restrict_eq_self_of_ae_mem p.time] at k

/-- A martingale in a null direction of the angular diffusion has
no residual increment. This uses first moments of the force only. -/
theorem change_zero (j : u ∈ tests y i)
    (l : ∀ x, Transition.Jet.bracket (frequency y i) u u x = 0) :
    corrected u last =ᵐ[P] corrected u first := by
  have e : (∫ z, penalty (change u last z) ∂P) = 0 := by
    refine le_antisymm (ge_of_tendsto' (p.defect_limit j) fun _ => p.penalty_mesh j l _)
      (integral_nonneg fun _ => penalty_nonneg _)
  have t := (integral_eq_zero_iff_of_nonneg_ae
    (ae_of_all _ fun _ => penalty_nonneg _) (p.penalty_int j last)).mp e
  filter_upwards [t] with z h
  exact sub_eq_zero.mp ((penalty_zero _).mp h)

/-- One exceptional set works for the whole continuous time interval. -/
theorem constant (j : u ∈ tests y i)
    (l : ∀ x, Transition.Jet.bracket (frequency y i) u u x = 0) :
    ∀ᵐ z ∂P, ∀ t ∈ I, compensatedAt u t z = corrected u first z := by
  have := p.finite
  have e (a : Stamp) : corrected u a =ᵐ[P] corrected u first := by
    apply ((p.martingale j).2 (le_last a)).symm.trans
    apply (condExp_congr_ae (m:=observed a) (p.change_zero j l)).trans
    rw [condExp_of_stronglyMeasurable (observed.le a)
      ((p.corrected_adapted j first).mono (observed.mono (first_le a))) (p.corrected_int j first)]
  filter_upwards [ae_all_iff.mpr e,p.real_value j] with z k v
  intro t r
  rw [← v.1 ⟨t,r⟩,realCorrected]
  simp only [k]
  exact tendsto_const_nhds.limUnder_eq

end Ledger

end Kinetic

end Gross.Tree

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
