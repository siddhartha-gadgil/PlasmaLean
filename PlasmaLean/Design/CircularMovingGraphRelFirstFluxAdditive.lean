/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelFirstFluxTrace

/-! # Additivity of source-corrected transfers from the currents alone -/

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

variable {ι : Type} {d : ι → ℝ} {R Q : ι → ℝ → Space → ℝ}
  {L : ι → ℝ → Space → Space} {g : Space → ℝ}

theorem local_flux (s : tsupport g ⊆ D) (J : ℝ → Space → Space) (t : ℝ) :
    testFlux g J t = ∫ x in D, fderiv ℝ g x (J t x) :=
  (setIntegral_eq_integral_of_forall_compl_eq_zero (fun x k => by
    rw [fderiv_of_notMem_tsupport ℝ (mt (@s x) k)]
    rfl)).symm

theorem measured_sum (a : Cuts.Regular D) (q : ∀ i, Balance W H (d i) (R i) (Q i) (L i))
    (sub : D ⊆ W) (r : T ∈ Icc 0 H) (j : Finset ι)
    (e : ∀ t x, J t x = ∑ i ∈ j, L i t x)
    (c : ContDiff ℝ ∞ g) (k : HasCompactSupport g) (s : tsupport g ⊆ D) :
    measured g J T = ∑ i ∈ j, measured g (L i) T := by
  have u : uIcc (0:ℝ) T ⊆ Icc 0 H := by rw [uIcc_of_le r.1]; exact Icc_subset_Icc_right r.2
  have l (i : ι) : IntervalIntegrable (testFlux g (L i)) volume 0 T := by
    apply ((q i).weak _ c k (s.trans sub)).1.mono_set
    rw [uIcc_of_le (q i).duration]
    exact u
  unfold measured
  rw [Finset.sum_neg_distrib,← intervalIntegral.integral_finsetSum
    (f:=fun i => testFlux g (L i)) (fun i (_ : i ∈ j) => l i)]
  apply congrArg Neg.neg
  apply intervalIntegral.integral_congr
  intro t ht
  simp_rw [local_flux s,e,map_sum]
  exact integral_finsetSum j (fun i _ => (q i).integrable_test a sub (u ht) c)

theorem Probes.additive (a : Probes D) (p : Balance W H M ρ S J)
    (q : ∀ i, Balance W H (d i) (R i) (Q i) (L i))
    (sub : D ⊆ W) (r : T ∈ Icc 0 H) (j : Finset ι)
    (e : ∀ t x, J t x = ∑ i ∈ j, L i t x) :
    exported D ρ S T = ∑ i ∈ j, exported D (R i) (Q i) T := by
  refine tendsto_nhds_unique (a.trace p sub r) ((tendsto_finsetSum j
    (fun i _ => a.trace (q i) sub r)).congr' ?_)
  filter_upwards [Ioc_mem_nhdsGT zero_lt_one] with t h
  exact (measured_sum a.regular q sub r j e (a.smooth t h) (a.compact t h) (a.sub t h)).symm

end FirstFlux

end Dilute
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
