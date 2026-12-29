/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedHeatDose

/-! # Whole-vessel heat crossover and strict margins in keV -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
open Fields MeasureTheory Set Filter Topology Metric
open Bath.Burn Bath.Burn.Rel
open scoped NNReal ENNReal ContDiff RealInnerProductSpace
open Layer Flight.Species Kernel
namespace Matched.Resolved
open Mild Rel.Transfer Mollifier Column
open Mild.Pulse Flight Rel.Kernel.Local.Reaction PhaseData
open scoped Classical
open Spatial Cuts PhotonCost Withdrawal
namespace Removal
open Distributed MeteredRun
open scoped Interval
open Conduction Planar.Kinetic MaxwellGroup Bath.Burn.Retain
namespace Pair

variable {τ β c e M w Λ L F t A B C : ℝ} {v : Device τ β}
    {x : Zone v.a c 1} {y : Zone v.a c 0.9} {rate : Fin 6 → ℝ → ℝ}
    {S₀ : ℝ → Ray.MatrixField} {u : Traces v} {J : Gaps u}
    {W : Set Space} {hi : Rel.Collision.A+7000 ≤ F}
    {b₀ : Family J x e M 10} {U : ℝ → Space → Cell}

variable {ρ ε K Δ : ℝ} {α : Fin 6 → ℝ} {D : Set Space}
    {b : Family J x (chargeUnit ε) M 10}
    {d : BalancedPulse b W S₀ w Λ L F hi rate} (r : Measurement d)

theorem lower_volume (h : Envelope v Λ D r.cells) (p : Result v b.P r.cells)
    (ht : t ∈ Ioc (0:ℝ) 10) :
    Lower (number r) t (extract r t) (count r t) (deposit r t) (radiation r t) := by
  obtain ⟨a,c,e,g⟩ := scaled r h (Ioc_subset_Icc_self ht)
  obtain ⟨k,l,m⟩ := p.lower t ht
  obtain ⟨u,i⟩ := max_lt_iff.mp k
  rw [Lower,max_lt_iff,number_eq r h,a,c,e,g]
  refine ⟨⟨?_,?_⟩,?_,?_⟩ <;> linarith only [u,i,l,m]

theorem crossover (h : Envelope v Λ D r.cells) (p : Result v b.P r.cells) :
    Control.Crosses (fun t => extract r t - deposit r t) := by
  have g (s : ℝ) (i : s ∈ Retain.I) :
      extract r s - deposit r s = (10:ℝ)^20 * difference v b.P r.cells s := by
    obtain ⟨a,_,c,_⟩ := scaled r h i
    rw [a,c,difference,mul_sub]
  obtain ⟨t,i,a,c,k,m⟩ := p.crossing
  have q : (0:ℝ) < 10^20 := by norm_num
  simp only [Control.Crosses]
  refine ⟨t,i,?_,?_,?_,?_⟩
  · rw [g t ⟨by linarith [i.1],by linarith [i.2]⟩,a,mul_zero]
  · intro s u
    rw [g s ⟨u.1.le,by linarith [u.2,i.2]⟩]
    exact mul_pos q (c s u)
  · intro s u
    rw [g s ⟨by linarith [u.1,i.1],u.2⟩]
    exact mul_neg_of_pos_of_neg q (k s u)
  intro s u
  rw [g s (Ioc_subset_Icc_self u),mul_eq_zero,or_iff_right q.ne',m s u]

end Pair

end Removal

end Matched.Resolved
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
