/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelFirstFluxStep

/-! # Additive asymptotic bounds for average transfers -/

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
open Rel.Kernel Vacuum Bath.Burn.Retain MeteredRun
open scoped NNReal RealInnerProductSpace
open MaxwellGroup Column

open scoped ContDiff ENNReal
namespace Dilute

open Rel.Transfer Rel.Kernel.Local Rel.Kernel.Local.Reaction
open PlasmaLean.Circular.Construction.Flow.Persist.Burn
open Real

namespace FirstFlux

open ReactionLaw PlasmaLean.Contract

open scoped Interval

variable {T H M K : ℝ} {W B D : Set Space}
    {ρ S : ℝ → Space → ℝ} {J : ℝ → Space → Space}


/-- An asymptotic bound, kept in explicit form so finitely many momentum
cells may have very different time scales. -/
def Envelope (F : ℝ → ℝ) (c K : ℝ) := ∃ G : ℝ → ℝ,
  Tendsto G (𝓝[>] 0) (𝓝 K) ∧ ∀ᶠ t in 𝓝[>] 0, |F t - c| ≤ G t

variable {F L : ℝ → ℝ} {b c : ℝ}

theorem Envelope.sum {ι : Type} (j : Finset ι) {F : ι → ℝ → ℝ} {c K : ι → ℝ}
    (h : ∀ i, Envelope (F i) (c i) (K i)) :
    Envelope (fun t => ∑ i ∈ j, F i t) (∑ i ∈ j, c i) (∑ i ∈ j, K i) := by
  unfold Envelope at h
  choose G d e using h
  refine ⟨fun t => ∑ i ∈ j, G i t,tendsto_finsetSum _ (fun i _ => d i),?_⟩
  filter_upwards [(eventually_all_finset j).mpr fun i _ => e i] with t ht
  rw [← Finset.sum_sub_distrib]
  exact le_trans (Finset.abs_sum_le_sum_abs _ j) (Finset.sum_le_sum ht)

theorem Envelope.shift (h : Envelope F b K)
    (e : ∀ᶠ t in 𝓝[>] 0, L t = F t) (a : |b - c| + K ≤ M) : Envelope L c M := by
  obtain ⟨G,d,r⟩ := h
  have l : Tendsto (fun t => G t + (M-K)) (𝓝[>] 0) (𝓝 M) := by
    simpa only [add_sub_cancel] using d.add_const (M-K)
  refine ⟨_,l,?_⟩
  filter_upwards [e,r] with t ht j
  rw [ht]
  exact le_trans (abs_sub_le _ b _) (by linarith only [j,a])

theorem Envelope.exact_limit (a : 0 ≤ K) (e : ∀ ε : ℝ, 0 < ε → Envelope F c (ε*K)) :
    Tendsto F (𝓝[>] 0) (𝓝 c) := by
  apply Metric.tendsto_nhds.mpr
  intro δ hd
  have u : 0 < K+1 := by linarith
  obtain ⟨G,h,b⟩ := e (δ/(K+1)) (div_pos hd u)
  have j : δ/(K+1)*K < δ := by
    calc δ/(K+1)*K < δ/(K+1)*(K+1) :=
            mul_lt_mul_of_pos_left (lt_add_one K) (div_pos hd u)
         _ = δ := div_mul_cancel₀ _ u.ne'
  filter_upwards [b,h.eventually (eventually_lt_nhds j)] with t x y
  rw [Real.dist_eq]
  exact x.trans_lt y

end FirstFlux

end Dilute
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
