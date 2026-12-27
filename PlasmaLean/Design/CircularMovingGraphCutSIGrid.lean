/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphCutSIBalance

/-! # Physical correction and grid estimates for the SI equations -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow
open Set Filter Topology Fields MeasureTheory Real
open scoped Interval
open PolynomialField Vacuum Design.RationalStellarator Real Rotation
open Harmonic Axis Control Forms Contract CircleEquation
open PlasmaLean.Circular.CoilControl.Newton

namespace Persist.GraphMetric
open PhaseData Frequency CoilControl CoilControl.SmoothBoundary CurvedFace
open scoped RealInnerProductSpace ContDiff
open Fields.QSRank
namespace Cuts

open Metric PhaseMoment Bath.Burn.Retain
open Bath.Burn Bath.Burn.Rel
namespace SI


namespace System
variable {A O W E : Set Space} (s : System W) (p : Powers)

/-- The lab and velocity observations differ before centering, even for
a radial momentum density. -/
theorem extra : s.meter.extra (s.signals p) =
    ∑ i, (s.u i).moment (kinetic i - (s.u i).rawWeight (mass i)) := by
  funext t x
  simp only [Thermal.extra,meter,signals,lab,Finset.sum_apply,← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  unfold Capped.raw Capped.moment PhaseMoment.mean
  rw [← integral_sub (((s.u i).parts (smooth i)).slice t x)
    (((s.u i).parts ((s.u i).raw_smooth (mass i))).slice t x)]
  apply integral_congr_ae
  filter_upwards with v
  rw [part,part,part,Pi.sub_apply,sub_mul]

theorem extra_weak (mw : MeasurableSet W) :
    Cube.Weak W (s.meter.extra (s.signals p)) := by
  rw [s.extra p]
  exact Cube.Weak.four mw fun i =>
    (s.u i).weak ((smooth i).sub ((s.u i).raw_smooth (mass i)))

def maxSpeed := ∑ i, scale i*light
def maxCount := Capped.numberBound s.u

theorem speed_pos : 0 ≤ maxSpeed :=
  Finset.sum_nonneg fun _ _ => mul_nonneg (Real.sqrt_nonneg _) (by norm_num [light])

theorem count_pos : 0 ≤ s.maxCount := by
  unfold maxCount Capped.numberBound
  exact Finset.sum_nonneg fun i _ => mul_nonneg (s.u i).nonneg measureReal_nonneg

theorem speed_bound (i : Fin 4) (v : Space) :
    ‖scale i • (s.u i).V v‖ ≤ maxSpeed := by
  rw [s.velocity i,norm_smul,Real.norm_of_nonneg (by unfold scale; positivity : 0 ≤ scale i)]
  exact (mul_le_mul_of_nonneg_left (speed_le i v) (by unfold scale; positivity)).trans
    (Finset.single_le_sum (f := fun j => scale j*light)
      (fun _ _ => mul_nonneg (Real.sqrt_nonneg _) (by norm_num [light])) (Finset.mem_univ _))

theorem counts (i : Fin 4) (t : ℝ) (x : Space) :
    s.meter.ρ i t x ≤ s.maxCount :=
  Capped.number_le s.u i t x

theorem measured (i : Fin 4) :
    Cube.Moments W maxSpeed (s.meter.ρ i) (s.meter.j i) :=
  (s.u i).moments (ae_of_all _ (s.speed_bound i))

theorem current_eq (i : PulseSpecies) (t : ℝ) (x : Space) :
    s.meter.j (position i) t x = velocityScale i • (s.signals p).current i t x := by
  rw [← scale_eq]
  rfl

theorem raw_int (fin : volume E ≠ ⊤) (i : Fin 4) (t : ℝ) :
    IntegrableOn (s.meter.raw i t) E := by
  have m := (s.u i).parts ((s.u i).raw_smooth (mass i))
  obtain ⟨M,b⟩ := m.uniform
  exact IntegrableOn.of_bound fin.lt_top
    (m.meas_mean.comp ((measurable_const (a := t)).prodMk measurable_id)).aestronglyMeasurable
    M (ae_of_all _ (b t))

theorem thermal {R : ℝ} (mw : MeasurableSet W) (fin : volume E ≠ ⊤)
    (quiet : ∀ j t, t ∈ I → ∀ᵐ z ∂volume.restrict W,
      z ∉ cthickening R (frontier A) → z ∉ cthickening R (frontier O) →
        s.flux j t z = 0) :
    ThermalLaws A O W E R maxSpeed s.maxCount (s.signals p) s.meter := by
  refine ⟨speed_pos,s.count_pos,fun _ => rfl,s.current_eq p,fun i t _ => s.raw_int fin i t,
    s.extra_weak p mw,s.measured,fun j t _ => ae_of_all _ (s.counts j t),?_⟩
  intro j t h
  filter_upwards [quiet j t h] with z hz
  intro u v
  change scale j • s.flux j t z = 0
  rw [hz u v,smul_zero]

end System

end SI
end Cuts
end Persist.GraphMetric
end PlasmaLean.Circular.Construction.Flow
