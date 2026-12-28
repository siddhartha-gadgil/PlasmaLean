/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialSlice

/-! # Integrability of each thermal contribution separately -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Pulse.Spatial
open Fields MeasureTheory Set Filter Topology Metric Column Sample FieldData
open GraphMetric GraphMetric.Cuts GraphMetric.Cuts.PhaseMoment Rel.Transfer Rel.Kernel.Local.Reaction
open PlasmaLean.Circular.Construction.Flow.Persist.Burn
open MaxwellGroup Flight Flight.Species RelJump
open Average (Spacetime V)
open scoped ENNReal ContDiff RealInnerProductSpace
/-- The law on an empty observation domain is automatic. We reuse the existing
bounded phase data and their integrability results before specifying a domain. -/
theorem empty_law (R : ℝ) (d s : PhaseMoment.Field ℝ) (j : PhaseMoment.Field Space) :
    Equation ∅ R d s j := by
  intro g _ _ e u _ v _
  have z : g = 0 := funext fun x => image_eq_zero_of_notMem_tsupport (fun k => e k)
  simp [z,PhaseMoment.tested,scalar]

abbrev Slot := GraphMetric.Cuts.Capped ∅

namespace Slot
variable (u : Slot) {h : Space → ℝ}

def advect (h : Space → ℝ) : PhaseMoment.Field ℝ :=
  fun t x p => fderiv ℝ h p (u.A t x p) * u.f t x p

def scatter (h : Space → ℝ) : PhaseMoment.Field ℝ :=
  fun t x p => u.Ω h p * u.f t x p

theorem birth (c : ContDiff ℝ ∞ h) : Major u.R (Cuts.part u.S h) := by
  obtain ⟨C,pc,b⟩ := u.bounded c.continuous
  refine ⟨(c.continuous.measurable.comp measurable_snd).mul u.source,
    fun _ => C*u.M,integrable_const _,fun t x => ?_⟩
  filter_upwards [b,u.bd t x] with p hp hq
  rw [Cuts.part,norm_mul]
  exact mul_le_mul hp hq.2.1 (norm_nonneg _) pc

theorem drift (c : ContDiff ℝ ∞ h) : Major u.R (u.advect h) := by
  have df := c.continuous_fderiv (by simp)
  obtain ⟨C,pc,b⟩ := u.bounded df
  have mb : Measurable (fun z : (ℝ × Space) × Space =>
      fderiv ℝ h z.2 (u.A z.1.1 z.1.2 z.2)) := by
    have ma := u.acceleration
    fun_prop
  refine ⟨mb.mul u.density, fun _ => C*u.M*u.M,integrable_const _,fun t x => ?_⟩
  filter_upwards [b,u.bd t x] with p hp hq
  rw [advect,norm_mul,Real.norm_of_nonneg hq.1.1]
  exact mul_le_mul (((fderiv ℝ h p).le_opNorm _).trans
    (mul_le_mul hp hq.2.2 (norm_nonneg _) pc)) hq.1.2 hq.1.1 (mul_nonneg pc u.nonneg)

theorem spin (c : ContDiff ℝ ∞ h) : Major u.R (u.scatter h) := by
  obtain ⟨m,K,b⟩ := u.angular h c
  refine ⟨(m.comp measurable_snd).mul u.density,fun p => K*(1+angularWeight p)*u.M,
    (((integrable_const _).add (angular_integrable _)).const_mul K).mul_const _,fun t x => ?_⟩
  filter_upwards [b,u.bd t x] with p hp hq
  rw [scatter,norm_mul,Real.norm_of_nonneg hq.1.1]
  exact mul_le_mul hp hq.1.2 hq.1.1 ((norm_nonneg _).trans hp)

theorem sum (c : ContDiff ℝ ∞ h) (t : ℝ) (x : Space) :
    mean u.R (Cuts.forcing u.f u.S u.A u.Ω h) t x =
      mean u.R (Cuts.part u.S h) t x + (mean u.R (u.advect h) t x + mean u.R (u.scatter h) t x) := by
  unfold mean
  rw [← integral_add ((u.drift c).slice t x) ((u.spin c).slice t x),
    ← integral_add (g := fun p => u.advect h t x p + u.scatter h t x p) ((u.birth c).slice t x) (((u.drift c).slice t x).add ((u.spin c).slice t x))]
  simp [Cuts.forcing,advect,scatter,Cuts.part,add_mul]

end Slot

end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Pulse.Spatial
