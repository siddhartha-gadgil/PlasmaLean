/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelColumnProjectTestLine

/-! # Tangential translation invariance throughout the central ball -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild
open Fields MeasureTheory Set Filter Topology Real
open scoped RealInnerProductSpace ContDiff

open Metric MaxwellGroup Flight Flight.Species Average RelJump
open scoped NNReal ENNReal
open Cone Kernel.Local.Reaction Planar

namespace Column

variable {X : Type} [MeasurableSpace X] {μ : Measure X} [SFinite μ]
    {b : ℝ} {f : X → Space → ℝ}

/-- The allowed steps may be small, but any chord in a transverse
section of the ball can be subdivided. Every induction step uses just
one fixed measure-preserving translation. -/
theorem FlatDensity.chord (h : FlatDensity μ b f) (y : Space) (q : ⟪y,axis⟫ = 0) :
    ∀ᵐ u ∂μ.prod volume, u.2 ∈ closedBall (0:Space) b →
      u.2+y ∈ closedBall (0:Space) b → f u.1 (u.2+y) = f u.1 u.2 := by
  obtain ⟨n,d⟩ := pow_unbounded_of_one_lt ‖y‖ (by norm_num : (1:ℝ) < 2)
  induction n generalizing y with
  | zero =>
    have i := h y q (by simpa only [pow_zero] using d.le)
    exact i.mono fun _ a j _ => a j
  | succ n ih =>
    let v := (2:ℝ)⁻¹ • y
    have l : ‖v‖ < 2^n := by
      unfold v
      rw [norm_smul,Real.norm_eq_abs,abs_of_pos (by positivity)]
      rw [pow_succ] at d
      linarith
    have e : v + v = y := by
      unfold v
      rw [← add_smul,show (2:ℝ)⁻¹ + 2⁻¹ = 1 by norm_num,one_smul]
    have j := ih v (by simp [v,real_inner_smul_left,q]) l
    have a := (MeasurePreserving.id μ).prod (measurePreserving_add_right volume v)
    filter_upwards [j,a.quasiMeasurePreserving.ae j] with u sx sy hx hy
    have k : u.2+v ∈ closedBall (0:Space) b := by
      have m := (convex_closedBall (0:Space) b).midpoint_mem hx hy
      rw [midpoint_eq_smul_add,invOf_eq_inv] at m
      convert m using 1
      unfold v
      module
    have z : u.2 + v + v ∈ closedBall (0:Space) b := by rwa [add_assoc,e]
    rw [← e,← add_assoc]
    exact (sy k z).trans (sx hx k)

/-- Fubini allows the endpoints of transverse chords to vary together,
even though the null set for the original symmetry depended on the shift. -/
theorem FlatDensity.pairs_ball (h : FlatDensity μ b f) (m : Measurable (Function.uncurry f)) :
    ∀ᵐ u ∂μ.prod volume, ∀ᵐ v : Tangent, u.2 ∈ closedBall (0:Space) b →
      u.2+stack v 0 ∈ closedBall (0:Space) b → f u.1 (u.2+stack v 0) = f u.1 u.2 := by
  have k : Measurable (fun z : Tangent × (X × Space) => z.2.2+stack z.1 0) :=
    (measurable_snd.comp measurable_snd).add
      (stack_meas.comp (measurable_fst.prodMk measurable_const))
  have l : Measurable (fun z : Tangent × (X × Space) => f z.2.1 (z.2.2+stack z.1 0)) :=
    m.comp ((measurable_fst.comp measurable_snd).prodMk k)
  refine (Measure.ae_ae_comm ?_).mp (ae_of_all _ fun v => h.chord _ (flat_perp v))
  exact ((measurable_snd.comp measurable_snd) measurableSet_closedBall).imp
    ((k measurableSet_closedBall).imp (measurableSet_eq_fun l (m.comp measurable_snd)))

theorem FlatDensity.descend_ball (h : FlatDensity μ b f) (m : Measurable (Function.uncurry f)) :
    ∀ᵐ u ∂μ.prod (volume : Measure Space), ‖u.2‖ ≤ b → |u.2 2| ≤ b-2 →
      diskMean b f u.1 (u.2 2) = f u.1 u.2 := by
  filter_upwards [h.pairs_ball m] with u j x e
  have d : (fun v : Tangent => f u.1 (stack v (u.2 2))) =ᵐ[volume.restrict (ball 0 1)]
      fun _ => f u.1 u.2 := by
    have k := (measurePreserving_sub_right volume (lateral u.2)).quasiMeasurePreserving.ae j
    filter_upwards [ae_restrict_of_ae k,ae_restrict_mem measurableSet_ball] with v l hv
    have a : Cylinder b (stack v (u.2 2)) := by
      rw [Cylinder,lateral_stack,stack_axis]
      exact ⟨(mem_ball_zero_iff.mp hv).le,e⟩
    rw [← slide_stack]
    apply l (mem_closedBall_zero_iff.mpr x)
    rw [slide_stack,mem_closedBall_zero_iff]
    exact (cylinder_norm a).trans (by linarith)
  rw [diskMean,ite_eq_left e,average_congr d]
  exact setAverage_const (measure_ball_pos volume (0:Tangent) zero_lt_one).ne'
    measure_ball_lt_top.ne _

end Column
end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild
