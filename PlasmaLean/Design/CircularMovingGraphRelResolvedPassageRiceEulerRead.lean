/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedPassageRiceEulerDarboux

/-! # Convergence of right endpoint readings whenever the variation is finite -/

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

namespace Tally
variable {n j : ℕ} {a f : ℝ → ℝ} {C : ℝ}

theorem lower_le (σ : ℝ) (a : ℝ → ℝ) (b : ∀ t ∈ I, 0 ≤ f t) (n : ℕ) :
    lower σ a f n ≤ reading σ a f n := by
  apply Finset.sum_le_sum
  intro j r
  have h := Finset.mem_range.mp r
  exact mul_le_mul_of_nonneg_left (low_le b h (right_mem_Icc.mpr (order h))) mass_nonneg

theorem reading_le (σ : ℝ) (a : ℝ → ℝ) (b : ∀ t ∈ I, f t ≤ 1) (n : ℕ) :
    reading σ a f n ≤ changes σ a n := by
  apply Finset.sum_le_sum
  intro j _
  exact mul_le_of_le_one_right mass_nonneg (b _ (tick n (j+1)).property)

theorem reading_nonneg (σ : ℝ) (a : ℝ → ℝ) (b : ∀ t ∈ I, 0 ≤ f t) (n : ℕ) :
    0 ≤ reading σ a f n :=
  Finset.sum_nonneg fun j _ => mul_nonneg mass_nonneg (b _ (tick n (j+1)).property)

theorem close (σ : ℝ) (a : ℝ → ℝ) (c : ContinuousOn f I) {ε : ℝ} (p : 0 < ε) :
    ∀ᶠ n in atTop, reading σ a f n ≤ lower σ a f n + ε * changes σ a n := by
  obtain ⟨δ,g,l⟩ := Metric.uniformContinuousOn_iff.mp
    (isCompact_Icc.uniformContinuousOn_of_continuous c) ε p
  filter_upwards [tendsto_one_div_add_atTop_nhds_zero_nat.eventually
    (gt_mem_nhds g)] with n k
  rw [reading,lower,changes,Finset.mul_sum,← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro j r
  have h := Finset.mem_range.mp r
  have e : f (instant (tick n (j+1))) - ε ≤ low f n j := by
    apply le_low h
    intro t w
    have d : dist (instant (tick n (j+1))) t < δ := by
      rw [Real.dist_eq,abs_of_nonneg (sub_nonneg.mpr w.2)]
      exact ((sub_le_sub_left w.1 _).trans_eq (tick_step h).2).trans_lt k
    have m := l _ (tick n (j+1)).property t (sub_interval h w) d
    rw [Real.dist_eq,abs_lt] at m
    exact sub_le_comm.mp m.2.le
  have q := mul_le_mul_of_nonneg_left e (mass_nonneg (σ:=σ) (a:=a) (n:=n) (j:=j))
  rw [mul_sub] at q
  rw [mul_comm ε]
  exact sub_le_iff_le_add.mp q

theorem read_limit (c : ContinuousOn f I) (b : ∀ t ∈ I, f t ∈ Icc (0:ℝ) 1)
    (e : 0 ≤ C) (m : ∀ n, changes σ a n ≤ C) :
    ∃ x : ℝ, Tendsto (fun n => reading σ a f (mesh n)) atTop (𝓝 x) := by
  have g := fun t u => (b t u).1
  have h := fun t u => (b t u).2
  have l : BddAbove (Set.range (fun n => lower σ a f (mesh n))) := by
    refine ⟨C,?_⟩
    rintro _ ⟨n,rfl⟩
    exact (lower_le σ a g _).trans ((reading_le σ a h _).trans (m _))
  have r := tendsto_atTop_ciSup (lower_mono σ a g) l
  have z : Tendsto (fun n => reading σ a f n - lower σ a f n) atTop (𝓝 0) := by
    apply Metric.tendsto_nhds.mpr
    intro ε p
    have j : 0 < C+1 := by positivity
    have t : 0 < ε/(C+1) := by positivity
    filter_upwards [close σ a c t] with n u
    rw [Real.dist_eq,sub_zero,abs_of_nonneg (sub_nonneg.mpr (lower_le σ a g n))]
    have v := mul_lt_mul_of_pos_left ((m n).trans_lt (lt_add_one C)) t
    rw [div_mul_cancel₀ _ j.ne'] at v
    linarith
  exact ⟨_,by simpa using (z.comp mesh_top).add r⟩

end Tally

end Rice
end Orbit.Magnetic.Passage
end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
