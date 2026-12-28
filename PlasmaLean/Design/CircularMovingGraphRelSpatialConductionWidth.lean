/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialConductionFlow

/-! # Finite-width conduction bounds on each time slice -/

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


variable {i o : CurvedFace} {Ψ : Space ≃ₜ Space} {U V D W : Set Space}
    {μ p₁ p₂ β C₁ δ : ℝ}
variable {P : Parameters} {P₀ R N Q L C Λ : ℝ} {s : Sensors}
    {rate : Fin 6 → ℝ → ℝ} {r : MeteredRun v H x y ε P P₀ R N Q L s rate W C Λ tol}

variable {h d B : ℝ} {f : ℝ → ℝ}

/-- The cross-section weight in inverse metres. -/
def weighted (d : ℝ) (f : ℝ → ℝ) (s : ℝ) := d⁻¹ * f (d⁻¹*s)

theorem weighted_mass (pd : 0 < d) (f : ℝ → ℝ) :
    (∫ s, weighted d f s) = ∫ s, f s := by
  unfold weighted
  rw [integral_const_mul]
  have e := Measure.integral_comp_inv_smul_of_nonneg volume f pd.le
  simp only [smul_eq_mul, Module.finrank_self, pow_one] at e
  rw [e,inv_mul_cancel_left₀ pd.ne']

theorem Profile.bound (p : Profile h f) : ∃ B : ℝ, 0 ≤ B ∧ ∀ s, ‖f s‖ ≤ B := by
  obtain ⟨B,b⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (p.regular.continuous.continuousOn (s:=Icc (-h) h))
  refine ⟨max 0 B, le_max_left _ _, fun s => ?_⟩
  by_cases j : h ≤ |s|
  · rw [p.support s j,norm_zero]
    exact le_max_left ..
  exact (b s ((abs_lt.mp (lt_of_not_ge j)).imp le_of_lt le_of_lt)).trans (le_max_right ..)

theorem weighted_bound (pd : 0 < d) (b : ∀ s, ‖f s‖ ≤ B) (s : ℝ) :
    ‖weighted d f s‖ ≤ B / d := by
  rw [weighted,norm_mul,Real.norm_of_nonneg (inv_nonneg.mpr pd.le),div_eq_inv_mul]
  exact mul_le_mul_of_nonneg_left (b _) (inv_nonneg.mpr pd.le)

theorem weighted_cont (d : ℝ) (cf : Continuous f) : Continuous (weighted d f) := by
  unfold weighted
  fun_prop

theorem cut_dot (pd : 0 < d) (f : ℝ → ℝ) (F z : Space) :
    ⟪F,scale d (cut f) z⟫ = weighted d f (z 1) * (if 0 < z 0 then F 1 else 0) := by
  have c : 0 < Dilation.back d z 0 ↔ 0 < z 0 :=
    mul_pos_iff_of_pos_left (inv_pos.mpr pd)
  simp only [scale, cut, c, real_inner_smul_right]
  split
  · simp [weighted, Dilation.back, real_inner_smul_right, coordVec, mul_assoc]
  simp

/-- A single volume bound suffices at each scale. It is independent of the
species density, the wall motion and the width of the test profile. -/
def CollarBound (v : TraceVacuum l j A₀ B₀ D₀ E₀) (M Λ : ℝ) : Prop :=
  volume.real (MeteredRun.collar v (SI.light*Λ) (SI.light*13)) ≤ M * (SI.light*Λ)^2

theorem collar_eventually (v : TraceVacuum l j A₀ B₀ D₀ E₀) :
    ∃ M : ℝ, 0 < M ∧ ∀ᶠ Λ in atTop, CollarBound v M Λ := by
  have e : Cuts.Regular ∅ :=
    ⟨isOpen_empty,Bornology.isBounded_empty,1,one_pos,by simp⟩
  obtain ⟨M,p,r⟩ := common_collar v e (by simp)
  refine ⟨M,p,?_⟩
  filter_upwards [r] with Λ h
  obtain ⟨bad,w⟩ := h
  exact (measureReal_mono (collar_subset w (by norm_num : (13:ℝ) ≤ 23)) w.finite).trans w.size

variable (r : MeteredRun v H x y ε P P₀ R N Q L s rate W C Λ tol)

theorem current_eq (pl : 0 < Λ) (f : ℝ → ℝ) (t : ℝ) :
    currentSI r (cut f) t =
      ∫ z, weighted (SI.light*Λ) f (z 1) * flow r t z := by
  simp only [currentSI,cut_dot (mul_pos light_pos pl),flow]

/-- An instantaneous estimate in amperes, linear in the physical length
scale for any fixed profile. An estimate divided by *area* therefore tends
to zero. This alone gives no smallness relative to a coil current
proportional to the length scale. -/
theorem current_bound (he : 0 < ε) (pl : 0 < Λ) {M : ℝ} (w : CollarBound v M Λ)
    (pb : 0 ≤ B) (b : ∀ s, ‖f s‖ ≤ B) {t : ℝ} (ht : t ∈ Icc 0 10) :
    ‖currentSI r (cut f) t‖ ≤ B * cap ε P N L * M * (SI.light*Λ) := by
  let d := SI.light*Λ
  have pd := mul_pos light_pos pl
  obtain ⟨i,a⟩ := flow_slice r he pl ht
  rw [current_eq r pl]
  calc
    _ ≤ ∫ z, (B / d) * ‖flow r t z‖ := by
      apply norm_integral_le_of_norm_le (i.norm.const_mul _)
      filter_upwards with z
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_right (weighted_bound pd b _) (norm_nonneg _)
    _ = (B / d) * ∫ z, ‖flow r t z‖ := integral_const_mul _ _
    _ ≤ (B / d) * (cap ε P N L * (M * d^2)) :=
      mul_le_mul_of_nonneg_left (a.trans (mul_le_mul_of_nonneg_left w (cap_nonneg ..)))
        (div_nonneg pb pd.le)
    _ = _ := by unfold d; field_simp


end Conduction
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
