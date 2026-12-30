/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedAngularTiltTritiumExcess

/-! # A diagonal criterion for uniform tritium thresholds -/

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
open Mollifier Mollifier.Residual

variable {τ β c ε T M K₀ w Λ L F : ℝ} {v : Device τ β}
    {x : Zone v.a c 1} {e : ℝ} {rate : Fin 6 → ℝ → ℝ}
    {S : ℝ → Ray.MatrixField} {u : Traces v} {J : Gaps u}
    {W : Set Space} {hi : Rel.Collision.A+7000 ≤ F}


open Pulse MaxwellGroup RelJump
open Pulse.Spatial Cuts
variable {α : Fin 6 → ℝ} {b : Family J x (chargeUnit ε) M 10}


variable {d : BalancedPulse b W S w Λ L F hi rate} {C₀ K : ℝ} {D : Set Space}
  {y : Zone v.a c 0.9} {z : ℝ → Space → Cell}
open WaveZone MaxwellGroup.Kirchhoff Discrepancy.Exterior

variable {A B V : MaxwellGroup.State} {I : ℝ → MaxwellGroup.State} {s t δ : ℝ}

namespace Onset
open Angular

variable {dc : BalancedPulse b W S w Λ L F hi (fun i z => α i/z^3)}


namespace Tritium
open _root_.PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric.Relaxation Conduction.Transit.Heat Sample Transport Rel.Average
open Rel.Transfer Rel.Kernel.Local.Reaction
variable {a h g : Space → ℝ} {i : Fin 6}

variable {β' : Fin 6 → ℝ} {dd : BalancedPulse b W S w Λ L F hi (fun i z => β' i/z^3)}
  {r : Measurement dc} {r' : Measurement dd} {U : Set Space} {H : Species.Phase → ℝ}

variable {G G' : Space → Space → ℝ} {C R : ℝ}

variable {σ : ℝ}

variable {θ : ℝ → Fin 6 → ℝ}
    {device : ∀ t : ℝ, BalancedPulse b W S w Λ L F hi (fun i z => θ t i/z^3)}

open Sensor
variable {E : Space}

theorem diagonal_times (P : ℕ → ℝ → Prop)
    (bad : ∀ n : ℕ, ∀ r > (0:ℝ), ∃ t ∈ Ioo (0:ℝ) r, P n t) :
    ∃ u : ℕ → ℝ, StrictAnti u ∧ Tendsto u atTop (𝓝[>] 0) ∧ ∀ n, 0 < u n ∧ P n (u n) := by
  let bound := fun n : ℕ => (1:ℝ)/(n+1)
  have h (n : ℕ) (r : ℝ) : ∃ t : ℝ, 0 < t ∧ t ≤ bound n ∧
      (0 < r → t < r) ∧ P n t := by
    have p : 0 < bound n := by unfold bound; positivity
    by_cases k : 0 < r
    · obtain ⟨t,ht,q⟩ := bad n _ (lt_min p k)
      exact ⟨t,ht.1,((lt_min_iff.mp ht.2).1).le,fun _ => (lt_min_iff.mp ht.2).2,q⟩
    obtain ⟨t,ht,q⟩ := bad n _ p
    exact ⟨t,ht.1,ht.2.le,fun y => (k y).elim,q⟩
  choose f i using h
  let u : ℕ → ℝ := Nat.rec (f 0 0) (fun n t => f (n+1) t)
  have a (n : ℕ) : 0 < u n ∧ u n ≤ bound n ∧ P n (u n) := by
    cases n with
    | zero => exact ⟨(i 0 0).1,(i 0 0).2.1,(i 0 0).2.2.2⟩
    | succ n => exact ⟨(i _ (u n)).1,(i _ (u n)).2.1,(i _ (u n)).2.2.2⟩
  refine ⟨u,strictAnti_nat_of_succ_lt (fun n => ?_),?_,fun n => ⟨(a n).1,(a n).2.2⟩⟩
  · exact (i (n+1) (u n)).2.2.1 (a n).1
  apply tendsto_nhdsWithin_iff.mpr
  exact ⟨tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    tendsto_one_div_add_atTop_nhds_zero_nat (fun n => (a n).1.le) (fun n => (a n).2.1),
    Eventually.of_forall fun n => (a n).1⟩

theorem diagonal_rates {u r : ℕ → ℝ} (m : StrictAnti u)
    (p : ∀ n, 0 < u n) (q : ∀ n, 0 ≤ r n)
    (h : ∀ n, n+1 ≤ r n * u n) :
    ∃ ρ : ℝ → ℝ, (∀ t, 0 ≤ ρ t) ∧
      Tendsto (fun t => ρ t*t) (𝓝[>] 0) atTop ∧ ∀ n, ρ (u n) = r n := by
  let ρ := Function.extend u r (fun t => (t^2)⁻¹)
  have b (t : ℝ) (h : ¬∃ n, u n = t) : ρ t = (t^2)⁻¹ :=
    Function.extend_apply' _ _ _ h
  have a (n : ℕ) : ρ (u n) = r n := m.injective.extend_apply _ _ _
  refine ⟨ρ,?_,?_,a⟩
  · intro t
    by_cases k : ∃ n, u n = t
    · obtain ⟨n,rfl⟩ := k
      rw [a]
      exact q _
    rw [b t k]
    positivity
  apply Filter.tendsto_atTop.mpr
  intro K
  obtain ⟨n,w⟩ := exists_nat_gt K
  filter_upwards [Ioo_mem_nhdsGT (p n),tendsto_inv_nhdsGT_zero.eventually
    (eventually_ge_atTop K)] with t ht j
  by_cases k : ∃ i, u i = t
  · obtain ⟨i,rfl⟩ := k
    rw [a]
    have z : n < i := m.lt_iff_gt.mp ht.2
    exact ((w.le.trans (Nat.cast_le.mpr z.le)).trans (le_add_of_nonneg_right zero_le_one)).trans
      (h i)
  rw [b t k]
  have y := ht.1
  exact j.trans_eq (by field_simp)

end Tritium
end Onset


end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
