/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelMeridianSharpHeatEndpoint

/-! # Averaged Gaussian mass within a larger detector -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
open Bath.Burn Bath.Burn.Rel Rel.Mild CoilControl
open Rel.Kernel.Local.Reaction (Parameters)
open Rel.Transfer (Sensors)
open Fields MeasureTheory Set Filter Topology Metric Flight Flight.Species
open Pulse Cuts Real
open scoped RealInnerProductSpace Interval ContDiff NNReal
namespace Conduction.Transit.Heat

open Pulse Rel.Average Rel.Kernel Column.Change

variable {t u s h b R r z x y L a A K : ℝ}


variable {F : Space → ℝ} {X : Space}

def band (z h : ℝ) := Icc (z-h/2) (z+h/2)

def leakage (b h : ℝ) := 4*b / (h/2)^2

theorem band_volume (z : ℝ) (ph : 0 < h) : volume.real (band z h) = h := by
  rw [band,Real.volume_real_Icc,max_eq_left (by linarith)]
  ring

theorem band_close (hw : y ∈ band z h) : |z-y| ≤ h/2 := by
  rcases hw with ⟨l,u⟩
  rw [abs_le]
  constructor <;> linarith

theorem band_joint (j : Integrable F) (pb : 0 < b) (z h : ℝ) :
    Integrable (Function.uncurry (fun (w : ℝ) (x : Space) => F x * bell (b^2) (x 1 - w)))
      ((volume.restrict (band z h)).prod volume) := by
  have m : Continuous (fun y : ℝ × Space => bell (b^2) (y.2 1 - y.1)) := by
    unfold bell
    fun_prop
  have : IsFiniteMeasure (volume.restrict (band z h)) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact isCompact_Icc.measure_lt_top⟩
  refine (j.comp_snd (volume.restrict (band z h))).mul_bdd
    (c:=(√(b^2))⁻¹) m.aestronglyMeasurable ?_
  filter_upwards with x
  rw [Real.norm_eq_abs,abs_of_pos (bell_pos (by positivity) _)]
  exact bell_le (by positivity) _

theorem bell_covered (pb : 0 < b) (x z h : ℝ) :
    (∫ w in band z h, bell (b^2) (x-w)) ≤ cost := by
  have p : 0 < b^2 := by positivity
  have i := (envelope_int p).comp_sub_left x
  have m : Continuous (fun w : ℝ => bell (b^2) (x-w)) := by unfold bell; fun_prop
  apply le_trans (integral_mono (m.continuousOn.integrableOn_compact
    (show IsCompact (band z h) from isCompact_Icc)) i.restrict (fun _ => bell_envelope p _))
  apply le_trans (setIntegral_le_integral i (ae_of_all _ fun _ => envelope_nonneg _ _))
  rw [integral_sub_left_eq_self,envelope_mass p]

theorem bell_far (pb : 0 < b) (ph : 0 < h) (d : h ≤ |x-z|) :
    (∫ w in band z h, bell (b^2) (x-w)) ≤ h * leakage b h := by
  have m : Continuous (fun w : ℝ => bell (b^2) (x-w)) := by unfold bell; fun_prop
  have c : IsCompact (band z h) := isCompact_Icc
  have q : IntegrableOn (fun _ => leakage b h) (band z h) := integrableOn_const c.measure_ne_top
  apply le_trans (integral_mono_ae (m.continuousOn.integrableOn_compact c) q ?_)
  · rw [setIntegral_const,smul_eq_mul,band_volume z ph]
  filter_upwards [ae_restrict_mem c.measurableSet] with w hw
  have u := band_close hw
  have l := abs_sub_le x w z
  rw [abs_sub_comm w z] at l
  exact bell_tail pb (show 0 < h/2 by positivity) (by linarith)


end Conduction.Transit.Heat
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
