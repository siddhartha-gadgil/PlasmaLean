/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelDiscrepancyIdentify
public import PlasmaLean.Design.CircularMovingGraphRelRetardedTraceUniform

/-! # Uniform interior mass on backward cone cylinders -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Pulse.Discrepancy.Uniform
open Fields MeasureTheory Set Filter Topology Metric Planar Column Sheet Discrepancy.Comparison Lateral
open MaxwellGroup Flight Flight.Species RelJump
open Average (Spacetime)
open scoped ENNReal ContDiff RealInnerProductSpace

variable {T L : ℝ} {D : Set Space} {x : Space}

def stamp : (Space × ℝ) ≃ᵐ Spacetime :=
  MeasurableEquiv.prodComm.trans
    (WithLp.prodContinuousLinearEquiv 2 ℝ ℝ Space).toHomeomorph.toMeasurableEquiv.symm

theorem stamp_preserving (x : Space) (T : ℝ) :
    MeasurePreserving stamp (cylinder x T) (volume.restrict (sectionSet T (closedBall x T))) := by
  have m := (WithLp.volume_preserving_ofLp ℝ Space).restrict_preimage
    ((measurableSet_Ioo (a:=0) (b:=T)).prod (measurableSet_closedBall (x:=x) (ε:=T)))
  rw [Measure.volume_eq_prod,← Measure.prod_restrict,Measure.restrict_congr_set Ioo_ae_eq_Ioc] at m
  exact (m.symm (e:=(WithLp.prodContinuousLinearEquiv 2 ℝ ℝ Space).toHomeomorph.toMeasurableEquiv)).comp
    Measure.measurePreserving_swap

def cost (L : ℝ) (F : XP → ℝ) (z : Space × ℝ) :=
  ∫ p in closedBall (0:Space) L, |F (stamp z,p)|

theorem cost_meas {F : XP → ℝ} (m : Measurable F) : Measurable (cost L F) :=
  (m.comp ((stamp.measurable.comp measurable_fst).prodMk measurable_snd)).norm.stronglyMeasurable.integral_prod_right'.measurable

theorem cost_nonneg (F : XP → ℝ) (z : Space × ℝ) : 0 ≤ cost L F z :=
  integral_nonneg fun _ => abs_nonneg _

theorem cost_int {F : XP → ℝ} (i : Integrable F (zone T D L))
    (sub : closedBall x T ⊆ D) :
    Integrable (cost L F) (cylinder x T) ∧
    (∫ z, cost L F z ∂cylinder x T) ≤ ∫ y, |F y| ∂zone T D L := by
  have q := stamp_preserving x T
  have s : zone T (closedBall x T) L ≤ zone T D L :=
    Measure.prod_mono (Measure.restrict_mono
      (show sectionSet T (closedBall x T) ⊆ sectionSet T D from fun _ a => ⟨a.1,sub a.2⟩) le_rfl)
      le_rfl
  have j := i.abs.mono_measure s
  exact ⟨(q.integrable_comp_emb stamp.measurableEmbedding).mpr j.integral_prod_left,
    (q.integral_comp stamp.measurableEmbedding
      (fun u => ∫ p in closedBall (0:Space) L, |F (u,p)|)).trans_le
    ((integral_prod _ j).symm.trans_le (integral_mono_measure s
      (ae_of_all _ fun _ => abs_nonneg _) i.abs))⟩

theorem bulk {F : ℕ → XP → ℝ} (i : ∀ j, Integrable (F j) (zone T D L))
    (h : Tendsto (fun j => ∫ y, |F j y| ∂zone T D L) atTop (𝓝 0))
    {K : Set Space} (sub : ∀ x ∈ K, closedBall x T ⊆ D)
    {a : ℝ} (p : 0 < a) :
    ∀ᶠ j in atTop, ∀ x ∈ K, (∫ z, cost L (F j) z ∂cylinder x T) ≤ a := by
  filter_upwards [h.eventually (gt_mem_nhds p)] with j hj x hx
  exact (cost_int (i j) (sub x hx)).2.trans hj.le

end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Pulse.Discrepancy.Uniform
