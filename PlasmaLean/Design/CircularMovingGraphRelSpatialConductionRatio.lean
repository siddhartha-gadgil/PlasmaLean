/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialConductionAbsolute
public import PlasmaLean.Design.CircularMovingGraphRelSpatialDeviceLaunch

/-! # Ratios of true meridian current to individual winding currents -/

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


variable {i o : CurvedFace} {Ψ : Space ≃ₜ Space} {U V D W : Set Space}
    {μ p₁ p₂ β C₁ δ : ℝ}
variable {P : Parameters} {P₀ R N Q L C Λ : ℝ} {s : Sensors}
    {rate : Fin 6 → ℝ → ℝ} {r : MeteredRun v H x y ε P P₀ R N Q L s rate W C Λ tol}

variable {h M : ℝ} {T : Set ℝ}
variable (r : MeteredRun v H x y ε P P₀ R N Q L s rate W C Λ tol)
theorem absolute_fixed_cut (w : WallData v H μ p₁ p₂ β i o U V D W Ψ C₁)
    (he : 0 < ε) (sg : Sample.Singular L rate) (ph : 0 < h) (ready : Ready v W h Λ) (cb : CollarBound v M Λ)
    (ct : T.Countable) (sub : T ⊆ Icc (0:ℝ) 10)
    {G : ℝ → Prop} (g : ∀ᵐ η ∂volume.restrict (band h (SI.light*Λ)), G η) :
    ∃ η ∈ band h (SI.light*Λ), GoodCut r T η ∧ G η ∧
      throughput r η ≤ (10 * carrierSI * M / h) * (SI.light*Λ) := by
  let S := band h (SI.light*Λ)
  have pd := mul_pos light_pos ready.1
  have pos : 0 < volume.real S := by
    rw [band_length pd ph]
    positivity
  have ne : volume.restrict S ≠ 0 := by
    rw [← measureReal_restrict_apply_univ S] at pos
    intro z
    rw [z] at pos
    simp at pos
  have a : ∀ᵐ η ∂volume.restrict S, η ∈ S ∧ GoodCut r T η ∧ G η :=
    (ae_restrict_mem (show MeasurableSet S from measurableSet_Ioo)).and
      ((good_cuts r w he ready ct sub).and g)
  have : IsFiniteMeasure (volume.restrict S) :=
    isFiniteMeasure_restrict.mpr measure_Ioo_lt_top.ne
  have i := (throughput_bound r he ready.1 cb).1
  have b := absolute_throughput r he sg ready.1 cb
  obtain ⟨η,g,k⟩ := exists_notMem_null_le_average ne i.restrict (ae_iff.mp a)
  obtain ⟨mem,good,gη⟩ := not_not.mp (show ¬¬(η ∈ S ∧ GoodCut r T η ∧ G η) from g)
  refine ⟨η,mem,good,gη,k.trans ?_⟩
  rw [setAverage_eq,smul_eq_mul,band_length pd ph]
  refine (mul_le_mul_of_nonneg_left
    ((setIntegral_le_integral i (ae_of_all _ (throughput_nonneg r)) (s:=S)).trans b)
    (inv_nonneg.mpr (by positivity))).trans_eq ?_
  field_simp [light_pos.ne']

theorem absolute_current {B : ℝ} {f : ℝ → ℝ} (he : 0 < ε) (sg : Sample.Singular L rate) (pl : 0 < Λ) {M : ℝ} (w : CollarBound v M Λ)
    (pb : 0 ≤ B) (b : ∀ s, ‖f s‖ ≤ B) {t : ℝ} (ht : t ∈ Icc 0 10) :
    ‖currentSI r (cut f) t‖ ≤ B * (2 * carrierSI) * M * (SI.light*Λ) := by
  let d := SI.light*Λ
  have pd := mul_pos light_pos pl
  have i := (flow_slice r he pl ht).1
  have a := absolute_flow r he sg pl ht
  rw [current_eq r pl]
  calc
    _ ≤ ∫ z, (B / d) * ‖flow r t z‖ := by
      apply norm_integral_le_of_norm_le (i.norm.const_mul _)
      filter_upwards with z
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_right (weighted_bound pd b _) (norm_nonneg _)
    _ = (B / d) * ∫ z, ‖flow r t z‖ := integral_const_mul _ _
    _ ≤ (B / d) * ((2 * carrierSI) * (M * d^2)) :=
      mul_le_mul_of_nonneg_left (a.trans (mul_le_mul_of_nonneg_left w (mul_nonneg (by norm_num) carrierSI_pos.le)))
        (div_nonneg pb pd.le)
    _ = _ := by unfold d; field_simp



/-- An upper bound for the ratio of mean absolute current to the magnitude
of a particular winding current, given the reference current A ≠ 0. -/
def ratio (ε M h A : ℝ) := carrierSI * M * magneticUnit ε / (h * |A|)

theorem ratio_identity (he : 0 < ε) (ph : 0 < h) {A d : ℝ} (pd : 0 < d) (a : A ≠ 0) :
    ratio ε M h A * |d / magneticUnit ε * A| = carrierSI * M / h * d := by
  have m := magnetic_positive he
  rw [ratio,abs_mul,abs_of_pos (div_pos pd m)]
  have p := abs_pos.mpr a
  field_simp

/-- Simultaneously for every nonzero reference winding current A, the
physical current is d/A_B times A with the same magnetic conversion A_B
as in `Device.Launch`. The bound does not depend on the momentum cutoff. -/
theorem fixed_ratio (w : WallData v H μ p₁ p₂ β i o U V D W Ψ C₁)
    (he : 0 < ε) (sg : Sample.Singular L rate)
    (ph : 0 < h) (ready : Ready v W h Λ) (cb : CollarBound v M Λ)
    (db : DiskBand v h (SI.light*Λ)) (ct : T.Countable) (sub : T ⊆ Icc (0:ℝ) 10) :
    ∃ η ∈ band h (SI.light*Λ), GoodCut r T η ∧ FrozenDisk r h T η ∧
      ∀ A : ℝ, A ≠ 0 → throughput r η / 10 ≤
        ratio ε M h A * |(SI.light*Λ) / magneticUnit ε * A| := by
  obtain ⟨η,e,g,f,p⟩ := absolute_fixed_cut r w he sg ph ready cb ct sub
    (frozen_disks r w he ready.1 db ct sub)
  refine ⟨η,e,g,f,fun A a => ?_⟩
  rw [ratio_identity he ph (mul_pos light_pos ready.1) a,div_le_iff₀ (by norm_num : (0:ℝ) < 10)]
  exact p.trans_eq (by ring)

theorem profile_ratio (he : 0 < ε) (sg : Sample.Singular L rate)
    (ph : 0 < h) (pl : 0 < Λ) (cb : CollarBound v M Λ)
    {A : ℝ} (a : A ≠ 0) {B : ℝ} {f : ℝ → ℝ}
    (pb : 0 ≤ B) (b : ∀ s, ‖f s‖ ≤ B) {t : ℝ} (ht : t ∈ Icc 0 10) :
    ‖currentSI r (cut f) t‖ ≤ 2*h*B *
      (ratio ε M h A * |(SI.light*Λ) / magneticUnit ε * A|) := by
  rw [ratio_identity he ph (mul_pos light_pos pl) a]
  exact (absolute_current r he sg pl cb pb b ht).trans_eq (by field_simp)


end Conduction
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
