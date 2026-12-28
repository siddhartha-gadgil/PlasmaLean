/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelStressObstructionPositive

/-! # Uniform comparison of momentum tests in a bounded phase volume -/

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

open MeteredRun Planar.Kinetic
variable {P : Parameters} {M L : ℝ} {u : Cell} {X : Space}

/-- Uniform absolute continuity in one momentum projection. The set of
momenta invisible to X is null, and the momentum cap is fixed. -/
theorem compare (h : X ≠ 0) (Y : Space) (i : Fin 6) {ε : ℝ} (e : 0 < ε)
    (M L : ℝ) :
    ∀ᶠ n : ℕ in atTop, ∀ {P : Parameters} {w : Cell}, Packed P M L w →
      component i w Y Y ≤ n * component i w X X + ε := by
  let c := closedBall (0:Space) L
  let x := stressTest (masses i) X X
  let y := stressTest (masses i) Y Y
  let r (n : ℕ) (p : Space) := max 0 (y p - n * x p)
  have cx : Continuous x := stressTest_cont (masses_pos i) _ _
  have cy : Continuous y := stressTest_cont (masses_pos i) _ _
  have cr (n) : Continuous (r n) := continuous_const.max (cy.sub (continuous_const.mul cx))
  have cp : IsCompact c := isCompact_closedBall _ _
  have nr (n p) : 0 ≤ r n p := le_max_left ..
  have lim : Tendsto (fun n => ∫ p in c, r n p) atTop (𝓝 0) := by
    rw [show (0:ℝ) = ∫ _p in c, (0:ℝ) by simp]
    apply tendsto_integral_of_dominated_convergence (F:=r) (fun p => ‖y p‖)
      (fun n => (cr n).aestronglyMeasurable) (cy.norm.continuousOn.integrableOn_compact cp)
    · intro n
      filter_upwards [ae_restrict_of_ae (positive i h)] with p l
      rw [Real.norm_of_nonneg (nr n p)]
      exact max_le (norm_nonneg _) ((sub_le_self _ (mul_nonneg
        (Nat.cast_nonneg _) l.le)).trans (le_abs_self _))
    filter_upwards [ae_restrict_of_ae (positive i h)] with p l
    have f := tendsto_natCast_atTop_atTop (R:=ℝ) |>.atTop_mul_const l
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [f.eventually (eventually_ge_atTop (y p))] with n hn
    exact (max_eq_left (sub_nonpos.mpr hn)).symm
  have q : Tendsto (fun n => M * ∫ p in c, r n p) atTop (𝓝 0) := by
    simpa using lim.const_mul M
  filter_upwards [q.eventually (gt_mem_nhds e)] with n hn P w a
  rw [cap_eq a,cap_eq a]
  have i₁ := on_cap a i cy
  have i₂ := (on_cap a i cx).const_mul (n:ℝ)
  have i₃ := ((cr n).continuousOn.integrableOn_compact (μ:=volume) cp).const_mul M
  refine le_trans ?_ (add_le_add le_rfl hn.le)
  rw [← integral_const_mul,← integral_const_mul,← integral_add i₂ i₃]
  apply integral_mono_ae i₁ (i₂.add i₃)
  filter_upwards [ae_restrict_of_ae (species_ae a.box i)] with p b
  change w (i,p) * y p ≤ n * (w (i,p) * x p) + M * r n p
  have z := (mul_le_mul_of_nonneg_left (le_max_right 0 (y p - n * x p)) b.1).trans
    (mul_le_mul_of_nonneg_right b.2 (nr n p))
  change w (i,p) * (y p - n * x p) ≤ M * r n p at z
  linarith only [z]

end StressObstruction
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
