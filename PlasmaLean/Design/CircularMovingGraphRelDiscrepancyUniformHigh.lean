/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelDiscrepancyUniformBulk

/-! # High momentum tails on almost every backward cone -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Pulse.Discrepancy.Uniform
open Fields MeasureTheory Set Filter Topology Metric Planar Column Sheet Discrepancy.Comparison Lateral
open MaxwellGroup Flight Flight.Species RelJump
open Average (Spacetime)
open scoped ENNReal ContDiff RealInnerProductSpace

variable {T L A : ℝ} {X K : Set Space} {Y H : XP → ℝ}

def high (L A : ℝ) (Y : XP → ℝ) (z : Space × ℝ) :=
  ∫ p in closedBall (0:Space) L \ closedBall 0 A, |Y (stamp z,p)|

theorem high_meas (m : Measurable Y) : Measurable (high L A Y) :=
  (m.comp ((stamp.measurable.comp measurable_fst).prodMk measurable_snd)).norm.stronglyMeasurable.integral_prod_right'.measurable

theorem high_cost (i : Integrable (fun x => Y x - H x) (zone T X L))
    (off : ∀ᵐ x ∂volume.restrict (sectionSet T X),
      ∀ᵐ p ∂volume.restrict (closedBall (0:Space) L), A < ‖p‖ → H (x,p) = 0)
    {x : Space} (sub : closedBall x T ⊆ X) :
    ∀ᵐ z ∂cylinder x T, high L A Y z ≤ cost L (fun y => Y y - H y) z := by
  have sb : volume.restrict (sectionSet T (closedBall x T)) ≤ volume.restrict (sectionSet T X) :=
    Measure.restrict_mono (show sectionSet T (closedBall x T) ⊆ sectionSet T X from
      fun _ hy => ⟨hy.1,sub hy.2⟩) le_rfl
  have q := (stamp_preserving x T).quasiMeasurePreserving
  filter_upwards [q.ae (ae_mono sb off),q.ae (ae_mono sb i.abs.prod_right_ae)] with z hz j
  have l : volume.restrict (closedBall (0:Space) L \ closedBall 0 A) ≤
      volume.restrict (closedBall 0 L) := Measure.restrict_mono sdiff_subset le_rfl
  apply le_trans _ (integral_mono_measure l (ae_of_all _ fun _ => abs_nonneg _) j)
  apply le_of_eq
  apply integral_congr_ae
  filter_upwards [ae_mono l hz,ae_restrict_mem (measurableSet_closedBall.diff measurableSet_closedBall)]
    with p hp h
  simp [hp (lt_of_not_ge fun k => h.2 (mem_closedBall_zero_iff.mpr k))]

theorem high_trace (mk : MeasurableSet K) (sub : ∀ x ∈ K, closedBall x T ⊆ X)
    (m : Measurable Y) (n : Measurable (fun y => Y y - H y))
    (i : Integrable (fun y => Y y - H y) (zone T X L))
    (off : ∀ᵐ x ∂volume.restrict (sectionSet T X),
      ∀ᵐ p ∂volume.restrict (closedBall (0:Space) L), A < ‖p‖ → H (x,p) = 0) :
    ∀ᵐ z ∂volume.restrict (K ×ˢ Icc 0 T),
      discrepancy (high L A Y) z ≤ discrepancy (cost L (fun y => Y y - H y)) z := by
  change ∀ᵐ z ∂(volume.prod volume).restrict (K ×ˢ Icc 0 T), _
  rw [← Measure.prod_restrict,Measure.ae_prod_iff_ae_ae
    (measurableSet_le (discrepancy_meas (high_meas m)) (discrepancy_meas (cost_meas n)))]
  filter_upwards [ae_restrict_mem mk] with x hx
  filter_upwards [retime (high_cost i off (sub x hx)),side_int (cost_int i (sub x hx)).1]
    with t h j
  exact integral_mono_of_nonneg (ae_of_all _ fun _ => integral_nonneg fun _ => abs_nonneg _) j h

end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Pulse.Discrepancy.Uniform
