/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialConductionPlanarBudget

/-! # Volume of velocities grazing a free ray -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
open Bath.Burn Bath.Burn.Rel Rel.Mild
open Fields MeasureTheory Set Filter Topology Metric Flight Flight.Species Real
open scoped RealInnerProductSpace Interval
namespace Conduction.PlanarResponse
open Planar.Line Rel.Average Rel.Collision

open Planar Planar.Kinetic
open scoped ContDiff
open Rel.Kernel Rel.Kernel.Local Rel.Kernel.Local.Reaction Column Column.Change
open Column.Change.Kato
namespace Opening

variable {T e M P D Z L : ℝ} {d : Calibrated} {par : Parameters}
    {angle : Fin 6 → ℝ → ℝ} {H : ℝ → Space} {l r₀ : Seed (charges e)}
    {h C R U : ℝ} {z : ℝ × ℝ} {v : ℝ} {i : Fin 6}

variable {η : ℝ}

def seam (i : Fin 6) (η h : ℝ) : Set RayPoint :=
  {y | |offset (Front.velocity i y.2) y.1| ≤ η*h}

theorem seam_meas (i : Fin 6) (η h : ℝ) : MeasurableSet (seam i η h) := by
  have u : Continuous (fun y : RayPoint => Front.velocity i y.2) :=
    (speed_smooth i).continuous.comp continuous_snd
  have v : Continuous (fun y : RayPoint => offset (Front.velocity i y.2) y.1) :=
    continuous_fst.snd.sub (u.mul continuous_fst.fst)
  exact measurableSet_le v.abs.measurable measurable_const

theorem seam_section (i : Fin 6) (η h s : ℝ) (p : Space) :
    Prod.mk s ⁻¹' ((fun z => (z,p)) ⁻¹' seam i η h) =
    Icc (Front.velocity i p*s - η*h) (Front.velocity i p*s + η*h) := by
  ext x
  simp only [seam,mem_preimage,mem_ofPred_eq,offset,abs_le,mem_Icc]
  constructor
  · rintro ⟨a,b⟩; exact ⟨by linarith,by linarith⟩
  rintro ⟨a,b⟩; exact ⟨by linarith,by linarith⟩

theorem seam_mass (i : Fin 6) (η h R : ℝ) :
    Front.region h R (seam i η h) = ENNReal.ofReal (2*η*h) * ENNReal.ofReal h *
      volume (ball (0:Space) R) := by
  have : SFinite (Planar.slab h) := by unfold Planar.slab; infer_instance
  rw [Front.region,Measure.prod_apply_symm (seam_meas i η h)]
  simp only [Planar.slab,Measure.prod_apply ((seam_meas i η h).preimage measurable_prodMk_right),
    seam_section,Real.volume_Icc,show ∀ a : ℝ, a+η*h-(a-η*h) = 2*η*h by intro a; ring,
    lintegral_const,Measure.restrict_apply_univ,Real.volume_Ioc,sub_zero]

theorem seam_limit (i : Fin 6) (pe : 0 < η) (ph : 0 < h) (cap : L < R) :
    (volume.restrict (fanRegion h L)).real (seam i η h) ≤
      2 * volume.real (ball (0:Space) R) * η * h^2 := by
  have m := fan_le (le_refl h) cap
  have n : Front.region h R (seam i η h) ≠ ⊤ := by
    rw [seam_mass]
    exact ENNReal.mul_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top)
      measure_ball_lt_top.ne
  apply (ENNReal.toReal_mono n (m (seam i η h))).trans
  rw [seam_mass,ENNReal.toReal_mul,ENNReal.toReal_mul,ENNReal.toReal_ofReal (by positivity),
    ENNReal.toReal_ofReal ph.le,measureReal_def]
  exact le_of_eq (by ring)

theorem off_seam (l r₀ : Seed (charges e)) (ph : 0 < h) (pe : 0 < η) (hz : 8*h ≤ Z)
    {y : RayPoint} (hy : y ∈ fanRegion h L) (away : y ∉ seam i η h) :
    ballistic l r₀ i y.1 y.2 = prior l r₀ Z i y := by
  let v := Front.velocity i y.2
  have sn : η*h < |offset v y.1| := not_le.mp away
  have a := hy.1.1.1
  have b := hy.1.1.2
  have c := hy.1.2.1
  have d := hy.1.2.2
  have o : |offset v y.1| ≤ Z := by
    apply (abs_sub _ _).trans
    rw [abs_mul,abs_of_pos a]
    have u : |v| ≤ 1 := speed i y.2
    linarith [mul_le_of_le_one_left a.le u,abs_lt.mpr (And.intro c d)]
  have q : offset v y.1 ≠ 0 := abs_pos.mp ((mul_pos pe ph).trans sn)
  change (window true y.1.1 v).indicator (fun _ => l.val (i,y.2)) y.1.2 +
    (window false y.1.1 v).indicator (fun _ => r₀.val (i,y.2)) y.1.2 =
    if |offset v y.1| ≤ Z then
      (if offset v y.1 < 0 then l.val (i,y.2) else r₀.val (i,y.2)) else 0
  rw [ite_eq_left o]
  rcases lt_or_gt_of_ne q with m|m
  · have j : y.1.2 < y.1.1*v := by rw [mul_comm]; exact sub_neg.mp m
    simp [window,indicator,c,d,j,not_lt_of_ge j.le,m]
  have j : y.1.1*v < y.1.2 := by rw [mul_comm]; exact sub_pos.mp m
  simp [window,indicator,c,d,j,not_lt_of_ge j.le,not_lt_of_ge m.le]

end Opening

end Conduction.PlanarResponse
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
