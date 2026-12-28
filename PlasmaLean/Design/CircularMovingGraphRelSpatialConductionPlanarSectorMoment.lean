/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialConductionPlanarSectorCeiling

/-! # Controlling singular weighted moments for two phase densities -/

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


variable {g k : Densities} {A : ℝ} {w : Space → ℝ}

private theorem scalar_moment_bound {a b w C A U : ℝ} (p : |a-b| ≤ C) (u : 0 ≤ U)
    (v : |w| ≤ A + U) : |a*w-b*w| ≤ A*|a-b| + C*U := by
  rw [← sub_mul,abs_mul]
  apply (mul_le_mul_of_nonneg_left v (abs_nonneg _)).trans
  nlinarith [mul_le_mul_of_nonneg_right p u]

theorem moment_difference (v : PhaseBox C g)
    (u : PhaseBox A k) (i : Fin 6) (z : ℝ × ℝ)
    (m : Measurable w) (j : IntegrableOn w (closedBall 0 L))
    (pU : 0 ≤ U) :
    |moment g L i w z - moment k L i w z| ≤
      U * distance g k L i z + (C+A) * tail w L U := by
  have y := moment_int v i z j
  have n := moment_int u i z j
  have t : IntegrableOn (fun p => |g i z p - k i z p|) (closedBall 0 L) := by
    have q := ((density_int v i L z).sub (density_int u i L z)).abs.restrict
      (s:=closedBall (0:Space) L)
    apply q.congr
    filter_upwards [ae_restrict_mem measurableSet_closedBall] with p hp
    simp [Change.density,hp]
  rw [moment,moment,← integral_sub y n,distance,tail,← integral_const_mul,← integral_const_mul,
    ← integral_add (t.integrable.const_mul _) ((high_int m j U).integrable.const_mul _)]
  apply abs_integral_le_integral_abs.trans
  apply integral_mono ((y.integrable.sub n.integrable).abs)
    ((t.integrable.const_mul _).add ((high_int m j U).integrable.const_mul _))
  intro p
  apply scalar_moment_bound
  · apply (abs_sub _ _).trans
    rw [abs_of_nonneg ((v i).2 z p).1,abs_of_nonneg ((u i).2 z p).1]
    exact add_le_add ((v i).2 z p).2 ((u i).2 z p).2
  · exact indicator_nonneg (fun _ _ => abs_nonneg _) _
  by_cases q : U < |w p| <;> simp [high,indicator,q,not_lt.mp,pU]


theorem moment_bounded_difference (v : PhaseBox C g) (u : PhaseBox A k)
    (i : Fin 6) (z : ℝ × ℝ) (c : Continuous w) (p : 0 ≤ U)
    (b : ∀ y, |w y| ≤ U) :
    |moment g L i w z - moment k L i w z| ≤ U * distance g k L i z := by
  have j : IntegrableOn w (closedBall (0:Space) L) := c.continuousOn.integrableOn_compact (isCompact_closedBall (0:Space) L)
  have h := moment_difference v u i z c.measurable j p
  have e : tail w L U = 0 :=
    setIntegral_eq_zero_of_forall_eq_zero fun y _ =>
      indicator_of_notMem (show y ∉ {x | U < |w x|} from not_lt.mpr (b y)) _
  rwa [e,mul_zero,add_zero] at h


theorem distance_slot (g k : Densities) (L : ℝ) (i : Fin 6) (z : ℝ × ℝ) :
    distance g k L i z = ∫ p, |Change.density L g i z p - Change.density L k i z p| := by
  rw [distance,← integral_indicator measurableSet_closedBall]
  apply integral_congr_ae
  filter_upwards with p
  by_cases h : p ∈ closedBall (0:Space) L <;> simp [Change.density,indicator,h]

theorem distance_total (g k : Densities) (L : ℝ) (i : Fin 6) (z : ℝ × ℝ) :
    distance g k L i z ≤ overall g k L z :=
  Finset.single_le_sum (f:=fun i => distance g k L i z)
    (fun _ _ => integral_nonneg fun _ => abs_nonneg _) (Finset.mem_univ i)

theorem overall_nonneg (g k : Densities) (L : ℝ) (z : ℝ × ℝ) : 0 ≤ overall g k L z :=
  Finset.sum_nonneg (fun _ _ => integral_nonneg fun _ => abs_nonneg _)

theorem overall_tri {a : Densities} {B : ℝ} (p : PhaseBox C g) (q : PhaseBox A k)
    (v : PhaseBox B a) (L : ℝ) (z : ℝ × ℝ) :
    overall g k L z ≤ overall g a L z + overall k a L z := by
  rw [overall,overall,overall,← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i _ => ?_
  have m := density_int p i L z
  have n := density_int q i L z
  have h := density_int v i L z
  simp_rw [distance_slot]
  erw [← integral_add (m.sub h).abs (n.sub h).abs]
  refine integral_mono (m.sub n).abs ((m.sub h).abs.add (n.sub h).abs) ?_
  intro x
  simp only [Pi.sub_apply]
  rw [abs_sub_comm (Change.density L k i z x) (Change.density L a i z x)]
  exact abs_sub_le _ _ _

end Opening

end Conduction.PlanarResponse
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
