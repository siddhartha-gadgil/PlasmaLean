/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelWithdrawalSource

/-! # The supported balance law tested on the entire open chamber -/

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
open scoped ContDiff ENNReal


namespace Withdrawal
open PhotonCost Conduction Rel.Transfer Rel.Kernel.Local.Reaction Planar.Kinetic Column MaxwellGroup

/-- A single smooth cutoff gives the identity on all time intervals,
even if no regularity of the chamber boundary is assumed. -/
theorem contained {V K : Set Space} {ρ S : ℝ → Space → ℝ} {J : ℝ → Space → Space} {M : ℝ}
    (b : Balance V 10 M ρ S J) (op : IsOpen V) (cp : IsCompact K) (sub : K ⊆ V)
    (away : ∀ t ∈ Retain.I, ∀ᵐ z, z ∉ K → ρ t z = 0 ∧ S t z = 0 ∧ J t z = 0)
    {s t : ℝ} (hs : s ∈ Retain.I) (ht : t ∈ Retain.I) :
    (∫ z in V, ρ t z) - (∫ z in V, ρ s z) = ∫ u in s..t, ∫ z in V, S u z := by
  obtain ⟨g,c,_,one,k,i⟩ := cp.exists_contDiff_cutoff_eventuallyEq_one op sub
  have fixed (z) (h : z ∈ K) : g =ᶠ[𝓝 z] fun _ => 1 := one z h
  have j {F : ℝ → Space → ℝ} {u : ℝ} (a : ∀ᵐ z, z ∉ K → F u z = 0) :
      testMass g F u = ∫ z in V, F u z := by
    rw [testMass,← integral_indicator op.measurableSet]
    apply integral_congr_ae
    filter_upwards [a] with z e
    by_cases h : z ∈ K
    · rw [indicator_of_mem (sub h),show g z = 1 from (fixed z h).eq_of_nhds,one_mul]
    rw [e h,mul_zero]
    by_cases w : z ∈ V
    · rw [indicator_of_mem w,e h]
    rw [indicator_of_notMem w]
  have f (u) (hu : u ∈ Retain.I) :
      testMass g ρ u = ∫ z in V, ρ u z := j ((away u hu).mono fun _ e h => (e h).1)
  have a : (∫ u in s..t, testMass g S u) = ∫ u in s..t, ∫ z in V, S u z := by
    apply intervalIntegral.integral_congr
    intro u hu
    exact j ((away u (uIcc_subset_Icc hs ht hu)).mono fun _ e h => (e h).2.1)
  have z : (∫ u in s..t, testFlux g J u) = 0 := by
    rw [← intervalIntegral.integral_zero]
    apply intervalIntegral.integral_congr
    intro u hu
    apply integral_eq_zero_of_ae
    filter_upwards [away u (uIcc_subset_Icc hs ht hu)] with y e
    by_cases h : y ∈ K
    · rw [(fixed y h).fderiv_eq]
      simp
    simp [(e h).2.2]
  have h := (b.weak g c k i).2 s hs t ht
  rwa [f s hs,f t ht,a,z,add_zero] at h

end Withdrawal
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
