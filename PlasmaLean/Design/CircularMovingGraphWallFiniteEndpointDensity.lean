/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphWallFiniteEndpointTrial

/-! # A quantitative density bound for an endpoint in its actual volume -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow
open Set Filter Topology Fields MeasureTheory Real
open scoped Interval
open PolynomialField Vacuum Design.RationalStellarator Real Rotation
open Harmonic Axis Control Forms Contract CircleEquation
open PlasmaLean.Circular.CoilControl.Newton

namespace Persist.GraphMetric
open Metric PhaseData CoilControl CoilControl.SmoothBoundary
open Fields.QSRank
open scoped RealInnerProductSpace ContDiff
open CurvedFace Frequency
namespace WallPath.Nonlinear


variable {D K W : Set Space} {V B A L X : Space → Space} {T Φ : Space ≃ₜ Space}
    {δ : ℝ}

namespace Endpoint.Candidate

theorem regular (a : Candidate D δ T) : ContDiff ℝ 1 T :=
  a.elim (fun h => h.endpoint.1) (fun m => m.regular)

theorem positive (a : Candidate D δ T) (w : Chart W V Φ) :
    ∀ x ∈ closure D, 0 < (fderiv ℝ (T.trans Φ) x).det :=
  a.elim (fun h => h.moved_positive w) (fun m => m.moved_positive w)

/-- Conservation of particle number after the shape change. -/
theorem physical (a : Candidate D δ T) (w : Chart W V Φ) (s : Side D B) (p γ : ℝ) :
    IntegrableOn (plasmaDensity B (T.trans Φ) p γ) (Φ '' D) ∧
    IntegrableOn (density (T.trans Φ)) (Φ '' D) ∧
    (∫ y in Φ '' D, density (T.trans Φ) y) = volume.real D := by
  have c : ContDiff ℝ 1 (T.trans Φ) := (w.smooth.of_le (by norm_num)).comp a.regular
  have j := a.positive w
  rw [← a.moved]
  exact ⟨Euler.integrable s c j p γ,
    ((Euler.density_cont c j).integrableOn_compact
      (s.cp.image (T.trans Φ).continuous)).mono_set (image_mono subset_closure),
    Euler.mass s.md c j⟩

theorem heat_identity (a : Candidate D δ T) (w : Chart W V Φ)
    (cv : ContDiff ℝ 2 V) (s : Side D B) (p γ : ℝ) :
    IntegrableOn (fun y => heat p γ 1 (density (T.trans Φ) y)) (Φ '' D) ∧
    (∫ y in Φ '' D, heat p γ 1 (density (T.trans Φ) y)) =
      ∫ x in D, compression V (density T) p γ x := by
  have d (x : Space) (_ : x ∈ D) :=
    (w.smooth.differentiable (by norm_num) x).hasFDerivAt.hasFDerivWithinAt (s := D)
  have e : (fun x => |(fderiv ℝ Φ x).det| • heat p γ 1 (density (T.trans Φ) (Φ x))) =
      compression V (density T) p γ := by
    funext x
    have h := w.pos x
    rw [Euler.density_comp a.regular (w.smooth.of_le (by norm_num)),w.jac,abs_of_pos h,
      smul_eq_mul,compression]
    simp only [heat,div_one,one_mul]
    field_simp
  rw [integral_image_eq_integral_abs_det_fderiv_smul volume s.md d Φ.injective.injOn,
    integrableOn_image_iff_integrableOn_abs_det_fderiv_smul volume s.md d Φ.injective.injOn,e]
  exact ⟨compression_int s (a.mass s γ) cv w.pos p,rfl⟩

theorem density_bound (a : Candidate D δ T) (w : Chart W V Φ)
    (cv : ContDiff ℝ 2 V) (s : Side D B) {p γ : ℝ} (pp : 0 ≤ p) (pg : 1 < γ) :
    p*(∫ y in Φ '' D, |density (T.trans Φ) y-1|)^2 ≤
      (volume.real D + volume.real (Φ '' D)) * ∫ x in D, compression V (density T) p γ x := by
  have : IsFiniteMeasure (volume.restrict (Φ '' D)) :=
    ⟨by rw [Measure.restrict_apply_univ]
        exact (measure_mono (image_mono subset_closure)).trans_lt
          (s.cp.image Φ.continuous).measure_lt_top⟩
  have nr : 0 ≤ᵐ[volume.restrict (Φ '' D)] density (T.trans Φ) := by
    have md : MeasurableSet (Φ '' D) := Φ.toMeasurableEquiv.measurableSet_image.mpr s.md
    filter_upwards [ae_restrict_mem md] with x hx
    rw [← a.moved] at hx
    exact (Euler.density_pos (a.positive w) x (image_mono subset_closure hx)).le
  obtain ⟨_,ir,m⟩ := a.physical w s p γ
  obtain ⟨ih,e⟩ := a.heat_identity w cv s p γ
  have k := Euler.pinsker pp pg ir nr ih
  rw [m,measureReal_restrict_apply_univ,e] at k
  exact k

end Endpoint.Candidate

end WallPath.Nonlinear
end Persist.GraphMetric
end PlasmaLean.Circular.Construction.Flow
