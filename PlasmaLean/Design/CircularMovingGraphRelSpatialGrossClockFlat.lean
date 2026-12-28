/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialGrossClockRecord

/-! # Uniform spatial stocks and supplies near a cut -/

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

namespace Gross.Clock
open scoped Interval
open Gross.Cone

variable {K : Set (ℝ × Space)} {x y z : ℝ × Space}

variable {D W A : Set Space} {M a b s t : ℝ} {ρ S : ℝ → Space → ℝ}
    {J : ℝ → Space → Space} {g : Space → ℝ}


/-- Spatially homogeneous slices, up to null sets which may depend on
the observation time. -/
def Uniform (A : Set Space) (ρ : ℝ → Space → ℝ) :=
  ∀ t ∈ I, ∃ k : ℝ, ∀ᵐ x ∂volume.restrict A, ρ t x = k

theorem Uniform.mono (h : Uniform A ρ) (e : D ⊆ A) : Uniform D ρ := by
  intro t ht
  obtain ⟨k,q⟩ := h t ht
  exact ⟨k,ae_restrict_of_ae_restrict_of_subset e q⟩

theorem Uniform.add (h : Uniform A ρ) (j : Uniform A S) : Uniform A (ρ+S) := by
  intro t ht
  obtain ⟨k,p⟩ := h t ht
  obtain ⟨l,q⟩ := j t ht
  exact ⟨k+l,(p.and q).mono fun _ i => congrArg₂ (·+·) i.1 i.2⟩

theorem Uniform.sum {ι : Type} [Fintype ι] {g : ι → ℝ → Space → ℝ}
    (h : ∀ i, Uniform A (g i)) : Uniform A (∑ i, g i) := by
  intro t ht
  choose k l using fun i => h i t ht
  refine ⟨∑ i, k i,?_⟩
  filter_upwards [ae_all_iff.mpr l] with x hx
  simp only [Finset.sum_apply,hx]

variable {frac : ℝ}

theorem risk_volume (e : A ⊆ D) (d : Regular D) (u : Thin A frac) :
    volume (risk A) ≤ ENNReal.ofReal frac * volume A := by
  have a : volume A ≠ ⊤ := measure_ne_top_of_subset e d.bd.measure_lt_top.ne
  have r := measure_ne_top_of_subset (show risk A ⊆ A from inter_subset_left) a
  have k := ENNReal.ofReal_le_ofReal u.small
  rw [ENNReal.ofReal_mul' measureReal_nonneg,measureReal_def,measureReal_def,
    ENNReal.ofReal_toReal a,ENNReal.ofReal_toReal r] at k
  exact k

theorem Uniform.thin (h : Uniform A ρ) (ht : t ∈ I) (e : A ⊆ D)
    (d : Regular D) (u : Thin A frac) :
    (∫⁻ x in risk A, ENNReal.ofReal (ρ t x)) ≤
      ENNReal.ofReal frac * ∫⁻ x in A, ENNReal.ofReal (ρ t x) := by
  obtain ⟨k,q⟩ := h t ht
  have v (U : Set Space) (l : U ⊆ A) :
      (∫⁻ x in U, ENNReal.ofReal (ρ t x)) = ENNReal.ofReal k * volume U := by
    rw [lintegral_congr_ae (g:=fun _ => ENNReal.ofReal k)
      ((ae_restrict_of_ae_restrict_of_subset l q).mono fun _ hx => congrArg _ hx),
      lintegral_const,Measure.restrict_apply_univ]
  rw [v (risk A) inter_subset_left,v _ Subset.rfl,mul_left_comm]
  exact mul_le_mul' le_rfl (risk_volume e d u)

theorem Uniform.stock (h : Uniform A ρ) (ht : t ∈ I) (e : A ⊆ D)
    (d : Regular D) (u : Thin A frac) :
    Clock.stock D ρ t (risk A) ≤ ENNReal.ofReal frac * Clock.stock D ρ t A := by
  have r := risk_measurable u.meas
  have l : risk A ⊆ D := inter_subset_left.trans e
  rw [Clock.stock,withDensity_apply _ r,withDensity_apply _ u.meas,
    Measure.restrict_restrict r,Measure.restrict_restrict u.meas,
    inter_eq_self_of_subset_left l,inter_eq_self_of_subset_left e]
  exact h.thin ht e d u

end Gross.Clock

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
