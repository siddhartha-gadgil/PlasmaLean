/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelColumnWeakSpinCommute

/-! # Joint recovery of the angular error after differentiation -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild
open Fields MeasureTheory Set Filter Topology

open Metric Real
open scoped NNReal
open scoped Interval
open MaxwellGroup Flight Flight.Species
open scoped ENNReal

namespace Column

open Metric
open scoped RealInnerProductSpace ContDiff
open Rel.Kernel Rel.Kernel.Local

open Kernel.Local.Reaction Planar

namespace Change

namespace WeakSpin

open Translate

variable {T a b α : ℝ} {K : Set Y} {j : Fin 3}
    {F : ℝ → Y → ℝ} {G : ℝ × Y → ℝ}

def remainder (F : ℝ → Y → ℝ) (α a b : ℝ) (j : Fin 3) (t : ℝ) : Y → ℝ :=
  rotation j (spinError (F t) (rectangle a b) (softRate α b) j)

theorem twice {k : Y → ℝ} (u : Confined T F) (c : ContDiff ℝ ∞ k)
    (s : HasCompactSupport k) (l : ∀ t, LocallyIntegrable (F t) volume) (i : Fin 3) :
    Confined T (fun t => rotation i (rotation i (sweep (F t) k))) := by
  have d := tangent_smooth i
  have h := u.first c s l (Confined.spatial ((d.continuous_fderiv (by simp)).clm_apply d.continuous))
  have v := h.add (u.second c s l d.continuous)
  convert v using 1
  ext t x
  exact rotation_twice (sweep_smooth (l t) c s) i x

theorem confined (f : Confined T F) (l : ∀ t, LocallyIntegrable (F t) volume)
    (α : ℝ) (pa : 0 < a) (pb : 0 < b) (j : Fin 3) :
    Confined T (remainder F α a b j) := by
  have c := rectangle_smooth a b
  have s := rectangle_compact pa pb
  have p := softRate_smooth α b
  have w := fun t => weighted_local (softRate_bound α pb) (l t)
  have z := (twice (f.weighted p.continuous) c s w j).sub
    ((Confined.spatial (p.continuous.comp continuous_snd)).mul (twice f c s l j))
  convert z using 1
  ext t x
  have q : SpinFree (fun z => softRate α b z.2) := fun _ => softRate_radial _ _
  exact spin_deriv (rotation_smooth (sweep_smooth (w t) c s) j)
    (rotation_smooth (sweep_smooth (l t) c s) j)
    (p.comp contDiff_snd) q j x

def transform (G : ℝ × Y → ℝ) (α a δ : ℝ) (j : Fin 3) (z : ℝ × Y) :=
  ∫ u, angularCoeff a (fun p => α/‖p‖^3) j δ z u * G (Translate.shift z u)

theorem transform_meas (m : Measurable G) (α a δ : ℝ) (j : Fin 3) :
    Measurable (transform G α a δ j) := by
  have v : Measurable (fun x : (ℝ × Y) × Y =>
      angularCoeff a (fun p => α/‖p‖^3) j δ x.1 x.2 * G (Translate.shift x.1 x.2)) := by
    have t : Continuous (fun y : Y => ((0:ℝ),axisVelocity j y.2)) :=
      (tangent_smooth j).continuous
    unfold angularCoeff Translate.shift
    refine Measurable.mul (Measurable.mul (by fun_prop) ?_) (m.comp (by fun_prop))
    exact (((rectangle_smooth (a*δ) δ).continuous_fderiv (by simp)).comp
      continuous_snd |>.clm_apply (t.comp continuous_fst.snd)).measurable
  exact v.stronglyMeasurable.integral_prod_right'.measurable

end WeakSpin

end Change

end Column

end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild
