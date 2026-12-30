/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedPassageRiceShortQuick

/-! # Counting disjoint drops using adapted decisions -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
open Fields MeasureTheory Set Filter Topology Metric
open Bath.Burn Bath.Burn.Rel
open scoped NNReal ENNReal ContDiff RealInnerProductSpace

open Layer
namespace Matched

open PhaseData CoilControl CoilControl.SmoothBoundary CurvedFace Dilute.FirstFlux
open Fields.QSRank Vacuum RelBackground
open scoped Classical

namespace Resolved
open Kernel Flight Flight.Species Rel.Mild MaxwellGroup
open Rel.Kernel.Local.Reaction (Parameters Activation)
open Rel.Transfer (Sensors)
open Rel.Transfer.Sensors (shift)
open scoped Interval

open Pulse SheetRun Column
open Pulse.Discrepancy Pulse.Discrepancy.Exterior Pulse.Discrepancy.Comparison
open Pulse.Exterior Mollifier
variable {τ β c ε M w Λ L F : ℝ} {v : Device τ β}
    {x : Zone v.a c 1} {y : Zone v.a c 0.9} {rate : Fin 6 → ℝ → ℝ}
    {S : ℝ → Ray.MatrixField} {u : Traces v} {J : Gaps u}
    {W : Set Space} {hi : Rel.Collision.A+7000 ≤ F}
    {b : Family J x (Spatial.chargeUnit ε) M 10} {a : Space} {z : ℝ → Space → Cell}

open Forms Contract

open Mild.Pulse.Spatial Cuts Bath.Burn.Retain
open Burn.Operating hiding I Layer SpatialLedger SpatialErrors
variable {α : Fin 6 → ℝ} {d : BalancedPulse b W S w Λ L F hi (fun i t => α i/t^3)}

variable {A D : Set Space} {i : Fin 4} {n : Space} {ℓ : ℝ}
open Gross.Tree.Kinetic
namespace Orbit.Magnetic.Passage

namespace Rice
open Gross Gross.Tree Gross.Transition
open CoilControl.Newton Sheet
open scoped Classical
variable {X : Gross.Angle → Space} {R Z : ℝ → ℝ → ℝ} {σ : ℝ}

namespace Encounter
variable {Y : SI.System W} {P : Measure Kinetic.Book} {z : Kinetic.Book}
    {t Δ : ℝ}

namespace Detector
variable {v : ℕ → ℝ} {inside : ℕ → Prop} {j k : ℕ}

/-- Start on the upper plateau. Stop at zero or on leaving the band. -/
def armed (v : ℕ → ℝ) (inside : ℕ → Prop) : ℕ → Prop
  | 0 => inside 0 ∧ v 0 = 1
  | j+1 => inside (j+1) ∧ (v (j+1) = 1 ∨ (armed v inside j ∧ v (j+1) ≠ 0))

theorem arm (m : inside j) (a : v j = 1) : armed v inside j := by
  cases j
  · exact ⟨m,a⟩
  exact ⟨m,.inl a⟩

theorem location (m : armed v inside j) : inside j := by
  cases j <;> exact m.1

def drops (v : ℕ → ℝ) (inside : ℕ → Prop) (N : ℕ) :=
  (Finset.range N).filter fun j => armed v inside j ∧ v (j+1) = 0

theorem detect {N : ℕ} (u : j ≤ k) (w : k ≤ N)
    (m : ∀ l ∈ Icc j k, inside l) (a : v j = 1) (b : v k = 0) :
    ∃ l ∈ drops v inside N, j ≤ l ∧ l < k := by
  by_contra! h
  have g (l : ℕ) (x : j ≤ l) (y : l ≤ k) : armed v inside l ∧ v l ≠ 0 := by
    induction l, x using Nat.le_induction with
    | base => exact ⟨arm (m _ ⟨le_rfl,u⟩) a, a ▸ one_ne_zero⟩
    | succ l t ih =>
      have i := (ih (Nat.le_of_succ_le y)).1
      have r : v (l+1) ≠ 0 := by
        intro q
        exact (h _ (Finset.mem_filter.mpr
          ⟨Finset.mem_range.mpr (lt_of_lt_of_le y w),i,q⟩) t).not_gt y
      exact ⟨⟨m _ ⟨Nat.le_succ_of_le t,y⟩,.inr ⟨i,r⟩⟩,r⟩
  exact (g k u le_rfl).2 b

def reserve (v : ℕ → ℝ) (inside : ℕ → Prop) (j : ℕ) :=
  if armed v inside j then 1 - v j else 0

def charge (v : ℕ → ℝ) (inside : ℕ → Prop) (j : ℕ) :=
  if armed v inside j then v j - v (j+1) else 0

theorem step (h : v (j+1) ≤ 1) (inside : ℕ → Prop) :
    (if armed v inside j ∧ v (j+1) = 0 then (1 : ℝ) else 0) +
      reserve v inside (j+1) - reserve v inside j ≤ charge v inside j := by
  unfold reserve charge
  simp only [armed]
  grind

theorem budget (h : ∀ j, v j ≤ 1) (inside : ℕ → Prop) (N : ℕ) :
    ((drops v inside N).card : ℝ) ≤ ∑ j ∈ Finset.range N, charge v inside j := by
  have s := Finset.sum_le_sum (s:=Finset.range N) fun j _ => step (h (j+1)) inside
  rw [Finset.sum_sub_distrib,Finset.sum_add_distrib,add_sub_assoc,
    ← Finset.sum_sub_distrib,Finset.sum_range_sub,← Finset.sum_filter] at s
  have e : reserve v inside 0 = 0 := by simp [reserve,armed]; grind
  have a : 0 ≤ reserve v inside N := by
    unfold reserve
    split
    · exact sub_nonneg.mpr (h _)
    exact le_rfl
  rw [e,sub_zero,Finset.sum_const,nsmul_eq_mul,mul_one] at s
  exact le_trans (le_add_of_nonneg_right a) s

end Detector
end Encounter

end Rice
end Orbit.Magnetic.Passage
end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
