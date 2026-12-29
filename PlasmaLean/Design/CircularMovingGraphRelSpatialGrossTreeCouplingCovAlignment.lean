/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialGrossTreeCouplingCovStep

/-! # Arbitrarily fine uniform meshes through any two rational observations -/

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

theorem tick_order {j k : ℕ} (u : j ≤ 10*(n+1)) (m : k ≤ 10*(n+1)) :
    tick n j ≤ tick n k ↔ j ≤ k := by
  rw [← instant_le,tick_time u,tick_time m,
    div_le_div_iff_of_pos_right (by positivity : 0 < (n:ℝ)+1),Nat.cast_le]

theorem aligned (a : Stamp) {n : ℕ} (h : a.val.den ∣ n+1) :
    ∃ j ≤ 10*(n+1), tick n j = a := by
  obtain ⟨k,v⟩ := h
  have u : k ≠ 0 := fun e => by simp [e] at v
  have p : 0 ≤ a.val.num := Rat.num_nonneg.mpr (Rat.cast_nonneg.mp a.property.1)
  have m : (↑a.val.num.toNat : ℚ) = a.val.num := by exact_mod_cast Int.toNat_of_nonneg p
  let j := a.val.num.toNat*k
  have r : (j:ℚ)/(n+1:ℚ) = a.val := by
    rw [← Nat.cast_add_one,v,Nat.cast_mul]
    rw [Nat.cast_mul,m,mul_div_mul_right _ _ (by exact_mod_cast u),Rat.num_div_den]
  have t : a.val ≤ 10 := by exact_mod_cast a.property.2
  refine ⟨j,?_,Subtype.ext ?_⟩
  · have e := (div_le_iff₀ (by positivity : 0 < (n:ℚ)+1)).mp (r.le.trans t)
    exact_mod_cast e
  exact (min_eq_left (r.le.trans t)).trans r

theorem fine_mesh (a b : Stamp) :
    ∃ N : ℕ → ℕ, Tendsto N atTop atTop ∧ ∀ m,
      (∃ j ≤ 10*(N m+1), tick (N m) j = a) ∧
      ∃ k ≤ 10*(N m+1), tick (N m) k = b := by
  let d := a.val.den * b.val.den
  have u : 0 < d := Nat.mul_pos a.val.den_pos b.val.den_pos
  let N := fun m => d*(m+1)-1
  refine ⟨N,tendsto_atTop_mono (f:=id) ?_ tendsto_id,?_⟩
  · intro m
    have e := Nat.le_mul_of_pos_left (m+1) u
    unfold N id
    omega
  intro m
  have h : N m + 1 = d * (m+1) := Nat.sub_add_cancel (Nat.mul_pos u (Nat.succ_pos _))
  constructor
  · apply aligned
    rw [h]
    exact dvd_mul_of_dvd_left (dvd_mul_right _ _) _
  apply aligned
  rw [h]
  exact dvd_mul_of_dvd_left (dvd_mul_left _ _) _

end Kinetic

end Gross.Tree

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
