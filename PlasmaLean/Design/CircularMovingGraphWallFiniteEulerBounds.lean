/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphWallFiniteEulerPinsker

/-! # Quantitative density bounds on the physical image cells -/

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


variable {D W : Set Space} {V B : Space → Space} {T Φ : Space ≃ₜ Space}

namespace MaterialPath

variable {p γ : ℝ}

private theorem mass_pos (a : MaterialPath D T) (w : Chart W V Φ) (s : Side D B) :
    0 ≤ᵐ[volume.restrict (Φ '' D)] density (T.trans Φ) := by
  have md : MeasurableSet (Φ '' D) := Φ.toMeasurableEquiv.measurableSet_image.mpr s.md
  refine (ae_restrict_mem md).mono ?_
  intro x hx
  rw [← a.moved] at hx
  exact (Euler.density_pos (a.moved_positive w) x (image_mono subset_closure hx)).le

/-- Hellinger and total density errors on the moved domain. The total
particle mass in the last coefficient is the original volume, even when
the new volume is different. -/
theorem density_bounds (a : MaterialPath D T) (w : Chart W V Φ) (s : Side D B)
    (pp : 0 ≤ p) (g : 1 < γ) :
    2*p*(∫ y in Φ '' D, (√(density (T.trans Φ) y)-1)^2) ≤ plasmaHeat D (T.trans Φ) p γ ∧
    p*(∫ y in Φ '' D, |density (T.trans Φ) y-1|)^2 ≤
      (volume.real D + volume.real (Φ '' D)) * plasmaHeat D (T.trans Φ) p γ := by
  have : IsFiniteMeasure (volume.restrict (Φ '' D)) :=
    ⟨by rw [Measure.restrict_apply_univ]
        exact (measure_mono (image_mono subset_closure)).trans_lt
          (s.cp.image Φ.continuous).measure_lt_top⟩
  obtain ⟨_,ir,m⟩ := a.physical w s p γ
  have nr := a.mass_pos w s
  have ih := a.heat_integrable w s p γ
  have k := Euler.pinsker pp g ir nr ih
  rw [m,measureReal_restrict_apply_univ] at k
  rw [plasmaHeat,a.moved]
  exact ⟨Euler.hellinger pp g ir nr ih,k⟩

theorem plasmaHeat_nonneg (a : MaterialPath D T) (w : Chart W V Φ) (s : Side D B)
    (pp : 0 ≤ p) (g : 1 < γ) : 0 ≤ plasmaHeat D (T.trans Φ) p γ :=
  le_trans (mul_nonneg (by positivity)
    (integral_nonneg fun _ => sq_nonneg _)) (a.density_bounds w s pp g).1

theorem heat_zero_ae (a : MaterialPath D T) (w : Chart W V Φ) (s : Side D B)
    (pp : 0 < p) (g : 1 < γ) :
    plasmaHeat D (T.trans Φ) p γ = 0 ↔
      density (T.trans Φ) =ᵐ[volume.restrict (Φ '' D)] (fun _ => 1) := by
  have nr := a.mass_pos w s
  have ih := a.heat_integrable w s p γ
  have hn : 0 ≤ᵐ[volume.restrict (Φ '' D)] (fun x => heat p γ 1 (density (T.trans Φ) x)) :=
    nr.mono (fun _ h => heat_nonneg pp.le g one_pos h)
  rw [plasmaHeat,a.moved,integral_eq_zero_iff_of_nonneg_ae hn ih]
  constructor
  · intro z
    filter_upwards [z,nr] with x hx px
    exact (Euler.heat_zero_iff pp g px).mp hx
  · intro z
    filter_upwards [z,nr] with x hx px
    exact (Euler.heat_zero_iff pp g px).mpr hx

end MaterialPath

end WallPath.Nonlinear
end Persist.GraphMetric
end PlasmaLean.Circular.Construction.Flow
