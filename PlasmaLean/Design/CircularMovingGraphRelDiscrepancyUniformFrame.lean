/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelDiscrepancyUniformBulk

/-! # Rigid transport of the noncharacteristic cone law -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Pulse.Discrepancy.Uniform
open Fields MeasureTheory Set Filter Topology Metric Planar Column Sheet Discrepancy.Comparison Lateral
open MaxwellGroup Flight Flight.Species RelJump
open Average (Spacetime)
open scoped ENNReal ContDiff RealInnerProductSpace

open Rotate
variable (c : Coordinates) {x : Space} {T v : ℝ}

def turn := (position c).toMeasurableEquiv.prodCongr (MeasurableEquiv.refl ℝ)

theorem turn_mass : MeasurePreserving (turn c) volume volume := by
  have m : MeasurePreserving (position c) volume volume :=
    c.O.measurePreserving.comp (measurePreserving_sub_right volume c.origin)
  exact m.prod (MeasurePreserving.id _)

theorem turn_dist (x y : Space) : ‖position c y - position c x‖ = ‖y-x‖ := by
  rw [position_eq,position_eq,← map_sub,c.O.norm_map,sub_sub_sub_cancel_right]

theorem turn_cyl (x : Space) (T : ℝ) :
    MeasurePreserving (turn c) (cylinder x T) (cylinder (position c x) T) := by
  have m : MeasurePreserving (position c) volume volume :=
    c.O.measurePreserving.comp (measurePreserving_sub_right volume c.origin)
  have e : (position c) ⁻¹' closedBall (position c x) T = closedBall x T := by
    ext y
    simp [mem_closedBall,dist_eq_norm,turn_dist]
  have b := m.restrict_preimage (measurableSet_closedBall (x:=position c x) (ε:=T))
  rw [e] at b
  exact b.prod (MeasurePreserving.id _)

theorem turn_law {U G : Space × ℝ → ℝ} {F : Space × ℝ → Space}
    (r : Inputs x T v U F 0 G) :
    Inputs (position c x) T v (U ∘ (turn c).symm) (c.O ∘ F ∘ (turn c).symm)
      0 (G ∘ (turn c).symm) := by
  have m := turn_cyl c x T
  have s := m.symm
  refine ⟨?_,integrableOn_zero,s.integrable_comp_of_integrable r.error,
    r.density.comp (turn c).symm.measurable,s.integrable_comp_of_integrable r.mass,
    fun _ => r.pos _,?_⟩
  · intro φ a b d ca cb pos t0 off
    let O := c.O.toContinuousLinearEquiv.toContinuousLinearMap
    have cd : Continuous (turn c) :=
      ((position c).continuous.comp continuous_fst).prodMk continuous_snd
    have dd (y : Space) : HasFDerivAt (position c) O y := by
      have h := O.hasFDerivAt (x:=y-c.origin)
      simpa only [ContinuousLinearMap.comp_id] using!
        (h.comp y ((hasFDerivAt_id (𝕜:=ℝ) y).sub_const c.origin))
    obtain ⟨i,j⟩ := r.law (φ ∘ turn c) (a ∘ turn c) (fun z => (b (turn c z)).comp O)
      (fun y t => ⟨(d (position c y) t).1,(d (position c y) t).2.comp y (dd y)⟩)
      (ca.comp cd) ((cb.comp cd).clm_comp continuous_const)
      (fun y t h => pos (position c y) t h) (fun y => t0 (position c y))
      (fun y t h e => off (position c y) t h ((turn_dist c x y).symm ▸ e))
    dsimp only at i j ⊢
    refine ⟨(m.integrable_comp_emb (turn c).measurableEmbedding).mp ?_,?_⟩
    · simpa only [Function.comp_def,MeasurableEquiv.symm_apply_apply] using! i
    rw [← m.integral_comp (turn c).measurableEmbedding,← m.integral_comp
      (turn c).measurableEmbedding (fun p => (G ∘ (turn c).symm) p * φ p)]
    simpa only [Function.comp_def,MeasurableEquiv.symm_apply_apply,Pi.zero_apply,zero_mul,
      integral_zero,zero_add] using! j
  filter_upwards [s.quasiMeasurePreserving.ae r.speed] with y h
  simpa only [Function.comp_apply,c.O.norm_map] using! h

theorem turn_discrepancy (W : Space × ℝ → ℝ) (z : Space × ℝ) :
    discrepancy (W ∘ (turn c).symm) (turn c z) = discrepancy W z := by
  have m : MeasurePreserving (position c) volume volume :=
    c.O.measurePreserving.comp (measurePreserving_sub_right volume c.origin)
  have e : (position c) ⁻¹' ball (position c z.1) z.2 = ball z.1 z.2 := by
    ext y
    simp [mem_ball,dist_eq_norm,turn_dist]
  have b := m.restrict_preimage (measurableSet_ball (x:=position c z.1) (ε:=z.2))
  rw [e] at b
  change (∫ y in ball (position c z.1) z.2,
    W ((turn c).symm (y,z.2-‖y-position c z.1‖))) = _
  rw [← b.integral_comp (position c).toMeasurableEquiv.measurableEmbedding]
  apply integral_congr_ae
  filter_upwards with y
  rw [turn_dist]
  exact congrArg W ((turn c).symm_apply_apply (y,z.2-‖y-z.1‖))

end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Pulse.Discrepancy.Uniform
