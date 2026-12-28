/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialConductionFraction

/-! # Electric displacement bounds for the measured meridians -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
open Bath.Burn Bath.Burn.Rel Rel.Mild CoilControl
open Rel.Kernel.Local.Reaction (Parameters)
open Rel.Transfer (Sensors)
open Fields MeasureTheory Set Filter Topology Metric Flight Flight.Species
open Pulse Cuts PhaseData
open Burn.Operating hiding I Layer SpatialLedger SpatialErrors

variable {K : Set Space} {l : ℝ} {j : Jet K 0} {A₀ B₀ D₀ E₀ : AnglePoint → Space}
    {a : Rel.Kernel.Preparation} {c ε : ℝ} {H : Space → Space}
    {v : TraceVacuum l j A₀ B₀ D₀ E₀} {x : Rel.Kernel.Zone a c 1} {y : Rel.Kernel.Zone a c 0.9}

open Bath.Burn.Retain PlasmaLean.Contract

open Spatial Stress Forms
open scoped RealInnerProductSpace

open Vacuum CoilControl.SmoothBoundary Real
open scoped ContDiff Interval
open MeteredRun
open Fields.QSRank MaxwellGroup Discrepancy.Rays.Maxwell.Actual
namespace Conduction
open Rel.Transfer Rel.Kernel.Local.Reaction Planar.Kinetic


variable {τ b δ h Λ : ℝ}
    {d : Device τ b} {x : Rel.Kernel.Zone d.a c 1} {y : Rel.Kernel.Zone d.a c 0.9}
    {P : Parameters} {P₀ R N Q L C tol : ℝ} {s : Sensors} {rate : Fin 6 → ℝ → ℝ}
    {r : MeteredRun d.v d.H x y ε P P₀ R N Q L s rate d.W C Λ tol}
    {T : Set ℝ} {t u η : ℝ}

theorem Fraction.signed (f : Fraction d h δ r) (ht : t ∈ Icc (0:ℝ) 10) :
    |signedMean r h t| < δ * |linkedSI d ε Λ| :=
  (signed_le_absolute r h t).trans_lt (f.instantaneous t ht)

private theorem Fraction.forward (f : Fraction d h δ r)
    (ht : t ∈ Icc (0:ℝ) 10) (hu : u ∈ Icc (0:ℝ) 10) (le : t ≤ u) :
    |displacementMean r h t - displacementMean r h u| ≤ δ * |linkedSI d ε Λ| * |u-t| := by
  rw [← f.balance t ht u hu le,← Real.norm_eq_abs]
  apply intervalIntegral.norm_integral_le_of_norm_le_const
  intro a ha
  rw [uIoc_of_le le] at ha
  rw [Real.norm_eq_abs]
  exact (f.signed ⟨ht.1.trans ha.1.le,ha.2.trans hu.2⟩).le

/-- The displacement in coulombs, averaged over the same physical band,
is Lipschitz on the pulse. This uses the conduction balance on every
interval, not a pointwise derivative of the weak electric field. -/
theorem Fraction.displacement (f : Fraction d h δ r)
    (ht : t ∈ Icc (0:ℝ) 10) (hu : u ∈ Icc (0:ℝ) 10) :
    |displacementMean r h t - displacementMean r h u| ≤ δ * |linkedSI d ε Λ| * |u-t| := by
  rcases le_total t u with h|h
  · exact f.forward ht hu h
  rw [abs_sub_comm,abs_sub_comm u]
  exact f.forward hu ht h

theorem Fraction.from_launch (f : Fraction d h δ r) (ht : t ∈ Icc (0:ℝ) 10) :
    |displacementMean r h t| ≤ δ * |linkedSI d ε Λ| * t := by
  have b := f.displacement (by simp : (0:ℝ) ∈ Icc 0 10) ht
  have z : displacementMean r h 0 = 0 := by
    rw [displacementMean,integral_eq_zero_of_ae (ae_restrict_of_ae (initial_flux r)),zero_div]
  simpa [z,abs_of_nonneg ht.1] using b

private theorem GoodCut.forward (a : GoodCut r T η)
    (ht : t ∈ Icc (0:ℝ) 10) (hu : u ∈ Icc (0:ℝ) 10) (le : t ≤ u) :
    |charge r η t - charge r η u| ≤ throughput r η := by
  rw [← a.evolution t ht u hu,← Real.norm_eq_abs,intervalIntegral.integral_of_le le]
  refine (norm_integral_le_integral_norm _).trans ?_
  apply setIntegral_mono_set
    ((intervalIntegrable_iff_integrableOn_Ioc_of_le (by norm_num : (0:ℝ) ≤ 10)).mp a.current.norm)
    (ae_of_all _ (fun _ => norm_nonneg _))
  exact ae_of_all _ (fun _ h => Ioc_subset_Ioc ht.1 hu.2 h)

theorem GoodCut.difference (a : GoodCut r T η)
    (ht : t ∈ Icc (0:ℝ) 10) (hu : u ∈ Icc (0:ℝ) 10) :
    |charge r η t - charge r η u| ≤ throughput r η := by
  rcases le_total t u with h|h
  · exact a.forward ht hu h
  rw [abs_sub_comm]
  exact a.forward hu ht h

/-- The selected cut is fixed for the entire schedule. Its continuous
representative is controlled for all pairs of times. Actual field readings
at the scheduled times agree with this representative. -/
theorem Fraction.fixed (f : Fraction d h δ r) (ct : T.Countable) (sub : T ⊆ Icc (0:ℝ) 10) :
    ∃ η ∈ band h (SI.light*Λ), GoodCut r T η ∧ FrozenDisk r h T η ∧
      throughput r η < 10 * (δ * |linkedSI d ε Λ|) ∧
      (∀ t ∈ Icc (0:ℝ) 10, ∀ u ∈ Icc (0:ℝ) 10,
        |charge r η t - charge r η u| < 10 * (δ * |linkedSI d ε Λ|)) ∧
      (∀ t ∈ T, |coulombs r t η| < 10 * (δ * |linkedSI d ε Λ|)) ∧
      ∀ t ∈ T, ∀ u ∈ T,
        |coulombs r t η - coulombs r u η| < 10 * (δ * |linkedSI d ε Λ|) := by
  obtain ⟨η,m,g,a,p⟩ := f.through T ct sub
  rw [div_lt_iff₀ (by norm_num : (0:ℝ)<10),mul_comm _ (10:ℝ)] at p
  refine ⟨η,m,g,a,p,fun _ ht _ hu => (g.difference ht hu).trans_lt p,?_,?_⟩
  · intro t ht
    rw [← (g.readings t ht).2.2,← Real.norm_eq_abs]
    exact (charge_bound r g.current (sub ht)).trans_lt p
  intro t ht u hu
  rw [← (g.readings t ht).2.2,← (g.readings u hu).2.2]
  exact (g.difference (sub ht) (sub hu)).trans_lt p

end Conduction
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
