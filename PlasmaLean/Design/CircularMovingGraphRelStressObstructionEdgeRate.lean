/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelStressObstructionEdgeTrace

/-! # Rates for compact probes of the kinetic balances -/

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

variable {W : Set Space} {M : ℝ} {g : Space → ℝ}
    {ρ S : ℝ → Space → ℝ} {J : ℝ → Space → Space} {f : Space → ℝ}

/-- A flux pairing is integrable on a time slice, with an explicit bound. -/
theorem slice_flux (mw : MeasurableSet W) (b : Balance W 10 M ρ S J)
    (c : ContDiff ℝ ∞ g) (k : HasCompactSupport g) (s : tsupport g ⊆ W)
    {t : ℝ} (h : t ∈ Icc (0:ℝ) 10) :
    Integrable (fun x => fderiv ℝ g x (J t x)) ∧
    ‖testFlux g J t‖ ≤ ∫ x, ‖fderiv ℝ g x‖ * M := by
  have i := ((c.continuous_fderiv (by simp)).norm.integrable_of_hasCompactSupport
    (μ:=volume) (k.fderiv ℝ).norm).mul_const M
  have v : ∀ᵐ x ∂volume, ‖fderiv ℝ g x (J t x)‖ ≤ ‖fderiv ℝ g x‖ * M := by
    filter_upwards [(ae_restrict_iff' mw).mp (b.flux t h)] with x hx
    by_cases d : x ∈ W
    · exact ((fderiv ℝ g x).le_opNorm _).trans (mul_le_mul_of_nonneg_left (hx d) (norm_nonneg _))
    simp [fderiv_of_notMem_tsupport ℝ (mt (@s x) d)]
  have mx : Measurable (J t) := b.current.comp (measurable_const.prodMk measurable_id)
  have dc := c.continuous_fderiv (by simp)
  exact ⟨i.mono'
    (show Measurable (fun x => fderiv ℝ g x (J t x)) by fun_prop).aestronglyMeasurable v,
    norm_integral_le_of_norm_le i v⟩

/-- The exact source and flux bounds give a Lipschitz constant for a
smooth spatial detector, with no division by the duration. -/
theorem detector_rate (mw : MeasurableSet W) (b : Balance W 10 M ρ S J)
    (c : ContDiff ℝ ∞ g) (k : HasCompactSupport g) (s : tsupport g ⊆ W)
    {t u : ℝ} (ht : t ∈ Icc (0:ℝ) 10) (hu : u ∈ Icc (0:ℝ) 10) :
    ‖testMass g ρ t - testMass g ρ u‖ ≤
      ((∫ x, ‖g x‖ * M) + ∫ x, ‖fderiv ℝ g x‖ * M) * |t-u| := by
  have h (w) (hw : w ∈ uIoc u t) : w ∈ Icc (0:ℝ) 10 :=
    uIcc_subset_Icc hu ht (uIoc_subset_uIcc hw)
  rw [(b.weak g c k s).2 u hu t ht,add_mul]
  apply (norm_add_le _ _).trans
  apply add_le_add
  · apply intervalIntegral.norm_integral_le_of_norm_le_const
    intro w hw
    exact norm_integral_le_of_norm_le
      ((c.continuous.norm.integrable_of_hasCompactSupport k.norm).mul_const M)
      (probe_bound mw s (b.source w (h w hw)))
  apply intervalIntegral.norm_integral_le_of_norm_le_const
  exact fun w hw => (slice_flux mw b c k s (h w hw)).2

/-- Each component of the probe derivative is again admissible. -/
theorem differential_probe (c : ContDiff ℝ ∞ g) (k : HasCompactSupport g)
    (s : tsupport g ⊆ W) (Y : Space) :
    let h (x : Space) := fderiv ℝ g x Y
    ContDiff ℝ ∞ h ∧ HasCompactSupport h ∧ tsupport h ⊆ W := by
  intro h
  have t : Function.support h ⊆ Function.support (fderiv ℝ g) :=
    fun x u v => u (by simp [h,v])
  exact ⟨(c.fderiv_right (by simp)).clm_apply contDiff_const,
    HasCompactSupport.of_support_subset_isCompact (k.fderiv ℝ) (t.trans subset_closure),
    (closure_mono t).trans ((tsupport_fderiv_subset ℝ).trans s)⟩

end StressObstruction
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
