/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelStressObstructionEdgeEntry

/-! # Lipschitz rates for the virial pairing itself -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
open Bath.Burn Bath.Burn.Rel Rel.Mild CoilControl
open Rel.Kernel.Local.Reaction (Parameters)
open Rel.Transfer (Sensors)
open Fields MeasureTheory Set Filter Topology Metric Flight Flight.Species
open Pulse Cuts PhaseData
open Burn.Operating hiding I Layer SpatialLedger SpatialErrors

open Rel.Kernel Rel.Kernel.Local.Reaction Spatial
open scoped RealInnerProductSpace ContDiff NNReal ENNReal

namespace StressObstruction

variable {W : Set Space} {g : Space → ℝ} {w : ℝ} {J : ℝ → Space → Space}
  {m : Fin 3 → ℝ} {ρ S : Fin 3 → ℝ → Space → ℝ} {j : Fin 3 → ℝ → Space → Space}

/-- Resolve a spatial derivative into three fixed sensors. -/
theorem decompose (mw : MeasurableSet W) (c : ContDiff ℝ ∞ g) (k : HasCompactSupport g)
    (s : tsupport g ⊆ W) (b : ∀ i, Balance W 10 (m i) (ρ i) (S i) (j i))
    (q : ∀ i t x, ⟪axes i,J t x⟫ = w * ρ i t x)
    {t : ℝ} (ht : t ∈ Icc (0:ℝ) 10) :
    testFlux g J t = w * ∑ i, testMass (fun x => fderiv ℝ g x (axes i)) (ρ i) t := by
  let f (i : Fin 3) (x : Space) := fderiv ℝ g x (axes i) * ρ i t x
  have h : ∀ i ∈ Finset.univ, Integrable (f i) := by
    intro i _
    obtain ⟨a,d,u⟩ := differential_probe c k s (axes i)
    exact probe_integrable mw a.continuous d u ((b i).density t ht).1 ((b i).density t ht).2
  simp only [testMass,testFlux]
  rw [← integral_finsetSum _ (f:=f) h,← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with x
  have e := congrArg (fderiv ℝ g x) (axes.sum_repr (J t x))
  simp only [map_sum,map_smul,axes.repr_apply_apply,q,smul_eq_mul] at e
  rw [← e,Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => by unfold f; ring

/-- A time Lipschitz constant is computed from the observable's three
component balances and two derivatives of the detector. -/
theorem virial_rate (mw : MeasurableSet W) (c : ContDiff ℝ ∞ g) (k : HasCompactSupport g)
    (s : tsupport g ⊆ W) (b : ∀ i, Balance W 10 (m i) (ρ i) (S i) (j i))
    (q : ∀ i t x, ⟪axes i,J t x⟫ = w * ρ i t x)
    {t u : ℝ} (ht : t ∈ Icc (0:ℝ) 10) (hu : u ∈ Icc (0:ℝ) 10) :
    let h (i : Fin 3) (x : Space) := fderiv ℝ g x (axes i)
    ‖testFlux g J t - testFlux g J u‖ ≤
      (‖w‖ * ∑ i, ((∫ x, ‖h i x‖ * m i) + ∫ x, ‖fderiv ℝ (h i) x‖ * m i)) * |t-u| := by
  intro h
  rw [decompose mw c k s b q ht,decompose mw c k s b q hu,
    ← mul_sub,← Finset.sum_sub_distrib,norm_mul,mul_assoc,Finset.sum_mul]
  refine mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans ?_) (norm_nonneg _)
  refine Finset.sum_le_sum fun i _ => ?_
  obtain ⟨a,d,l⟩ := differential_probe c k s (axes i)
  exact detector_rate mw (b i) a d l ht hu

end StressObstruction
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
