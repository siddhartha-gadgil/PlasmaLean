/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialConductionPlanarSectorReaction

/-! # The ballistic normal acceleration has zero instantaneous incident term -/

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


variable {J : ℝ × ℝ → Space} {A : ℝ}

/-- In a free radial launch the direct incident-field contribution
vanishes exactly. This leaves only the driven field of the actual
current, whose amplitude is at most linear at the opening. -/
theorem ballistic_normal (a : Launch l L) (b : Launch r₀ L)
    (k : PhaseBox A (ballistic l r₀)) (c : CurrentBox C J) (i : Fin 6)
    (H : ℝ → Space) (pt : 0 ≤ z.1) :
    |moment (ballistic l r₀) L i
      (normalResponse (masses i) (Line.electric H J z) (Line.magnetic H J z)) z| ≤
    (A*(4*C/masses i)*volume.real (closedBall (0:Space) L))*z.1 := by
  obtain ⟨f,g⟩ := Line.split H J z
  let E := Line.electric H 0 z
  let B := Line.magnetic H 0 z
  let u := Line.electric 0 J z
  let v := Line.magnetic 0 J z
  let r := normalResponse (masses i)
  have m := masses_pos i
  have j (X Y) := moment_int k i z ((normalResponse_cont m X Y).continuousOn.integrableOn_compact
    (isCompact_closedBall (0:Space) L))
  have zero : moment (ballistic l r₀) L i (r E B) z = 0 :=
    symmetric_moment a b i z (normalResponse_odd m (incident_electric H z) B)
  rw [f,g]
  change |moment (ballistic l r₀) L i (r (E+u) (B+v)) z| ≤ _
  have eq : moment (ballistic l r₀) L i (r (E+u) (B+v)) z =
      moment (ballistic l r₀) L i (r E B) z + moment (ballistic l r₀) L i (r u v) z := by
    rw [moment,moment,moment,← integral_add (j E B) (j u v)]
    refine integral_congr_ae (.of_forall fun p => ?_)
    simp only [r,normalResponse_add,mul_add]
  rw [eq,zero,zero_add,moment,← Real.norm_eq_abs]
  refine (norm_setIntegral_le_of_norm_le_const (isCompact_closedBall _ _).measure_lt_top
    (C:=A*(4*C/masses i*z.1)) ?_).trans_eq (by ring)
  intro p _
  rw [norm_mul,Real.norm_eq_abs,abs_of_nonneg ((k i).2 z p).1,Real.norm_eq_abs]
  refine mul_le_mul ((k i).2 z p).2 ?_ (abs_nonneg _) (((k i).2 z p).1.trans ((k i).2 z p).2)
  obtain ⟨x,y⟩ := c.fields pt z.2
  apply (normalResponse_bound m _ _ p).trans
  rw [div_mul_eq_mul_div]
  apply div_le_div_of_nonneg_right _ m.le
  change ‖Line.electric 0 J (z.1,z.2)‖ + ‖Line.magnetic 0 J (z.1,z.2)‖ ≤ _
  linarith


def normalLorentz (e L : ℝ) (g : Densities) (H : ℝ → Space) (i : Fin 6) (z : ℝ × ℝ) :=
  moment g L i (normalResponse (masses i)
    (Line.electric H (Kinetic.current e L g) z) (Line.magnetic H (Kinetic.current e L g) z)) z

theorem actual_normal (a : Launch l L) (b : Launch r₀ L)
    (k : PhaseBox A (ballistic l r₀)) {g : Densities} (p : PhaseBox C g) (i : Fin 6)
    (H : ℝ → Space) (pt : 0 ≤ z.1)
    (de : ‖Line.electric H (Kinetic.current e L g) z‖ ≤ D)
    (db : ‖Line.magnetic H (Kinetic.current e L g) z‖ ≤ D) :
    |normalLorentz e L g H i z| ≤
      ((|D|+|D|)/masses i) * overall g (ballistic l r₀) L z +
      (A*(4*currentCeiling e C L/masses i)*volume.real (closedBall (0:Space) L))*z.1 := by
  have m := masses_pos i
  let E := Line.electric H (Kinetic.current e L g) z
  let B := Line.magnetic H (Kinetic.current e L g) z
  let W := normalResponse (masses i) E B
  have v (x) : |W x| ≤ (|D|+|D|)/masses i :=
    (normalResponse_bound m E B x).trans (div_le_div_of_nonneg_right
      (add_le_add (de.trans (le_abs_self _)) (db.trans (le_abs_self _))) m.le)
  have t : 0 ≤ (|D|+|D|)/masses i := by positivity
  have j := (moment_bounded_difference (L:=L) p k i z (normalResponse_cont m E B) t v).trans
    (mul_le_mul_of_nonneg_left (distance_total _ _ _ i _) t)
  have u := ballistic_normal a b k (current_box p e L) i H pt
  have d := (abs_sub_abs_le_abs_sub _ _).trans j
  exact (sub_le_iff_le_add.mp d).trans (add_le_add le_rfl u)

end Opening

end Conduction.PlanarResponse
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
