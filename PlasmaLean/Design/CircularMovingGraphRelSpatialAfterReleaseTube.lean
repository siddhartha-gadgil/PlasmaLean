/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialAfterReleaseField

/-! # Exceptional volume and squared-error bounds after sheet release -/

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

open Spatial

variable {P : Parameters} {P₀ R N Q L C Λ : ℝ} {s : Sensors}
  {rate : Fin 6 → ℝ → ℝ} {W : Set Space}

open MaxwellGroup Column
namespace MeteredRun

variable (r : MeteredRun v H x y ε P P₀ R N Q L s rate W C Λ tol)

variable {B bad : Set Space} {M d h : ℝ}

theorem collar_subset
    (w : Tube (core v.R v.z) (core v.S v.w) B (SI.light*23) M d bad)
    (u : h ≤ 23) : collar v d (SI.light*h) ⊆ bad := by
  rw [collar,cthickening_union]
  have e := mul_le_mul_of_nonneg_left u light_pos.le
  exact union_subset ((cthickening_mono e _).trans w.inner) ((cthickening_mono e _).trans w.outer)

/-- The exceptional set works for all ten seconds and all metered runs.
Its physical volume is at most a constant times the square of the length scale. -/
theorem common_collar (v : TraceVacuum l j A₀ B₀ D₀ E₀)
    (b : Regular B) (ba : closure B ⊆ core v.R v.z) :
    ∃ M : ℝ, 0 < M ∧ ∀ᶠ Λ : ℝ in atTop, ∃ bad,
      Tube (core v.R v.z) (core v.S v.w) B (SI.light*23) M (SI.light*Λ) bad := by
  obtain ⟨K,p,g⟩ := common_tube (regular_core v.dom.inner v.dom.ci)
    (regular_core v.dom.outer v.dom.co) b ba v.dom.nested
    (mul_pos light_pos (by norm_num : (0:ℝ) < 23))
  exact ⟨K,p,(tendsto_id.const_mul_atTop light_pos).eventually g⟩

/-- This estimate includes integrability of the actual deviation. -/
theorem localized_sq {E : Type} [NormedAddCommGroup E] {f : Space → E}
    {D : Set Space} {k : ℝ} (mb : MeasurableSet bad) (fb : volume bad ≠ ⊤)
    (mf : AEStronglyMeasurable f (volume.restrict D))
    (bound : ∀ᵐ z ∂volume.restrict D, ‖f z‖ ≤ k)
    (off : ∀ᵐ z ∂volume.restrict D, z ∉ bad → f z = 0) :
    MemLp f 2 (volume.restrict D) ∧ (∫ z in D, ‖f z‖^2) ≤ k^2 * volume.real bad := by
  let F := bad.indicator (fun _ : Space => k^2)
  have hi : Integrable F volume := (integrable_indicator_iff mb).mpr (integrableOn_const fb)
  have a : ∀ᵐ z ∂volume.restrict D, ‖f z‖^2 ≤ F z := by
    filter_upwards [bound,off] with z b h
    by_cases e : z ∈ bad
    · rw [show F z = k^2 from indicator_of_mem e _]
      exact pow_le_pow_left₀ (norm_nonneg _) b _
    rw [show F z = 0 from indicator_of_notMem e _,h e,norm_zero]
    norm_num
  have i : Integrable (fun z => ‖f z‖^2) (volume.restrict D) := by
    apply hi.integrableOn.mono' (mf.norm.pow 2)
    filter_upwards [a] with z hz
    change ‖‖f z‖^2‖ ≤ F z
    rwa [Real.norm_of_nonneg (sq_nonneg _)]
  refine ⟨(memLp_two_iff_integrable_sq_norm mf).mpr i,(integral_mono_ae i hi.integrableOn a).trans ?_⟩
  have pf : 0 ≤ᵐ[volume] F :=
    ae_of_all _ fun _ => indicator_nonneg (fun _ _ => sq_nonneg _) _
  refine (setIntegral_le_integral hi pf).trans_eq ?_
  rw [show F = bad.indicator (fun _ : Space => k^2) from rfl,integral_indicator mb,
    setIntegral_const,smul_eq_mul,mul_comm]

/-- Mean-square error in reference volume coordinates. -/
def SquareBound {E : Type} [NormedAddCommGroup E] (D : Set Space) (d K : ℝ)
    (f : Space → E) : Prop :=
  MemLp f 2 (volume.restrict D) ∧
    (∫ z in D, ‖f z‖^2) / d^3 ≤ K / d

theorem square_bound {E : Type} [NormedAddCommGroup E] {f : Space → E}
    {D : Set Space} {k : ℝ} (pd : 0 < d)
    (w : Tube (core v.R v.z) (core v.S v.w) B (SI.light*23) M d bad)
    (mf : AEStronglyMeasurable f (volume.restrict D))
    (bound : ∀ᵐ z ∂volume.restrict D, ‖f z‖ ≤ k)
    (off : ∀ᵐ z ∂volume.restrict D, z ∉ bad → f z = 0) :
    SquareBound D d (k^2 * M) f := by
  obtain ⟨i,h⟩ := localized_sq w.measurable w.finite mf bound off
  refine ⟨i, (div_le_div_of_nonneg_right
    (h.trans (mul_le_mul_of_nonneg_left w.size (sq_nonneg _))) (pow_nonneg pd.le 3)).trans_eq ?_⟩
  field_simp

end MeteredRun
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
