/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelWindowReading

/-! # Maxwell balance and displacement at a fixed physical detector -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
open Bath.Burn Bath.Burn.Rel Rel.Mild CoilControl
open Rel.Kernel.Local.Reaction (Parameters)
open Rel.Transfer (Sensors)
open Fields MeasureTheory Set Filter Topology Metric Flight Flight.Species
open Pulse Cuts PhaseData
open Burn.Operating hiding I Layer SpatialLedger SpatialErrors

variable {tol : ℝ}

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


open Sample

variable {i o : CurvedFace} {Ψ : Space ≃ₜ Space} {U V D W : Set Space}
    {μ p₁ p₂ β C₁ δ : ℝ}
variable {P : Parameters} {P₀ R N Q L C Λ : ℝ} {s : Sensors}
    {rate : Fin 6 → ℝ → ℝ} {r : MeteredRun v H x y ε P P₀ R N Q L s rate W C Λ tol}

variable {ψ : Space → ℝ} {t : ℝ}
variable (r : MeteredRun v H x y ε P P₀ R N Q L s rate W C Λ tol)

variable {a₁ b h U₁ : ℝ}

theorem strip_part (p : a₁ ∈ band (h/2) Λ) (fit : 40 ≤ Λ*h)
    (pb : b ≤ SI.light*20) : strip a₁ b ⊆ band h (SI.light*Λ) := by
  rw [band] at p
  intro η k
  obtain ⟨a,d⟩ := p
  obtain ⟨e,f⟩ := k
  have l := mul_lt_mul_of_pos_left a light_pos
  have g := mul_lt_mul_of_pos_left d light_pos
  have q := mul_le_mul_of_nonneg_left fit light_pos.le
  exact ⟨by linarith,by linarith⟩

theorem reading_balance (w : WallData v H μ p₁ p₂ β i o U V D W Ψ C₁)
    (he : 0 < ε) (ready : Ready v W h Λ)
    (sub : strip a₁ b ⊆ band h (SI.light*Λ))
    {t u : ℝ} (ht : t ∈ Icc 0 10) (hu : u ∈ Icc 0 10) (le : t ≤ u) :
    (∫ a in t..u, signedReading r a₁ b a) =
      electricReading r a₁ b t - electricReading r a₁ b u := by
  let S := strip a₁ b
  have i : Integrable (Function.uncurry (amperes r))
      ((volume.restrict (Ioc t u)).prod (volume.restrict S)) := by
    exact (amperes_space_time r he ready.1 ht hu).mono_measure
      (Measure.prod_mono le_rfl Measure.restrict_le_self)
  unfold signedReading electricReading
  rw [intervalIntegral.integral_of_le le,integral_div,integral_integral_swap i,
    ← sub_div,← integral_sub (coulombs_int r w ready.1 ht).restrict
      (coulombs_int r w ready.1 hu).restrict]
  congr 1
  apply integral_congr_ae
  filter_upwards [ae_restrict_of_ae_restrict_of_subset sub
    (section_balance r w he ready ht hu le)] with η e
  rw [← intervalIntegral.integral_of_le le,e.2]

/-- The mean of absolute section currents, the signed measurement and
electric displacement use the same physical interval throughout. -/
structure Detector (a b limit : ℝ) : Prop where
  small : ∀ t ∈ Icc (0:ℝ) 10, reading r a b t < limit
  signed : ∀ t ∈ Icc (0:ℝ) 10, |signedReading r a b t| < limit
  balance : ∀ t ∈ Icc (0:ℝ) 10, ∀ u ∈ Icc (0:ℝ) 10, t ≤ u →
    (∫ s in t..u, signedReading r a b s) = electricReading r a b t - electricReading r a b u
  variation : ∀ t ∈ Icc (0:ℝ) 10, ∀ u ∈ Icc (0:ℝ) 10,
    |electricReading r a b t - electricReading r a b u| ≤ limit * |u-t|
  baseline : ∀ t ∈ Icc (0:ℝ) 10, |electricReading r a b t| ≤ limit * t

theorem detector (w : WallData v H μ p₁ p₂ β i o U V D W Ψ C₁)
    (he : 0 < ε) (ready : Ready v W h Λ)
    (sub : strip a₁ b ⊆ band h (SI.light*Λ)) (pb : 0 < b)
    (small : ∀ t ∈ Icc (0:ℝ) 10, reading r a₁ b t < U₁) :
    Detector r a₁ b U₁ := by
  have signed (t) (ht : t ∈ Icc 0 10) :=
    (reading_le r pb a₁ t).trans_lt (small t ht)
  have step (t) (ht : t ∈ Icc 0 10) (u) (hu : u ∈ Icc 0 10) (le : t ≤ u) :
      |electricReading r a₁ b t - electricReading r a₁ b u| ≤ U₁ * |u-t| := by
    rw [← reading_balance r w he ready sub ht hu le,← Real.norm_eq_abs]
    apply intervalIntegral.norm_integral_le_of_norm_le_const
    intro a ha
    rw [uIoc_of_le le] at ha
    rw [Real.norm_eq_abs]
    exact (signed a ⟨ht.1.trans ha.1.le,ha.2.trans hu.2⟩).le
  refine ⟨small,signed,fun _ ht _ hu => reading_balance r w he ready sub ht hu,?_,?_⟩
  · intro t ht u hu
    rcases le_total t u with h|h
    · exact step t ht u hu h
    rw [abs_sub_comm,abs_sub_comm u]
    exact step u hu t ht h
  intro t ht
  have z : electricReading r a₁ b 0 = 0 := by
    rw [electricReading,integral_eq_zero_of_ae (ae_restrict_of_ae (initial_flux r)),zero_div]
  simpa [z,abs_of_nonneg ht.1] using step 0 (by simp) t ht ht.1

end Conduction
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
