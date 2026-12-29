/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphMaxwellPromptEnergy
public import PlasmaLean.Design.CircularMovingGraphMaxwellSmoothSpatial
public import PlasmaLean.Design.CircularMovingGraphMaxwellSmoothStrong
public import PlasmaLean.Design.CircularMovingGraphMaxwellSmoothMatch

/-! # Transverse limits stable under small angular displacements -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
open Fields MeasureTheory Set Filter Topology Metric
open MaxwellGroup MaxwellGroup.Kirchhoff
open scoped RealInnerProductSpace ContDiff Interval

open PhaseData CoilControl CoilControl.SmoothBoundary CurvedFace
open PolynomialField Vacuum Design.RationalStellarator Stress
open CoilControl.Newton Sheet
namespace Prompt

/-- Directional limits also allowing the direction to vary. -/
def Trace (B : Space → Space) (x v b : Space) : Prop :=
  Tendsto (fun z : ℝ × Space => B (x + z.1 • z.2)) (𝓝[>] 0 ×ˢ 𝓝 v) (𝓝 b)

theorem approach (x v : Space) :
    Tendsto (fun z : ℝ × Space => x + z.1 • z.2) (𝓝[>] 0 ×ˢ 𝓝 v) (𝓝 x) := by
  have a : Tendsto (fun p : ℝ × Space => p.1) (𝓝[>] 0 ×ˢ 𝓝 v) (𝓝 0) :=
    tendsto_fst.mono_right nhdsWithin_le_nhds
  have y := (a.smul tendsto_snd).const_add x
  simpa only [zero_smul,add_zero] using y

variable {B : Space → Space} {x v b : Space}

theorem trace_cont (h : ContinuousAt B x) (v : Space) : Trace B x v (B x) :=
  h.tendsto.comp (approach x v)

theorem ray_near {t r : ℝ} {y : Space} (u : Space)
    (hu : u = v - t⁻¹ • (x + t • v - y)) (p : 0 < t) (l : t < r)
    (hy : ‖x + t • v - y‖ < t^2) :
    dist u v < r ∧ x + t • u = y := by
  constructor
  · rw [dist_comm,dist_eq_norm,hu,sub_sub_cancel,norm_smul,
      Real.norm_of_nonneg (inv_nonneg.mpr p.le)]
    exact (inv_mul_lt_iff₀ p).mpr
      (hy.trans_le (by rw [sq]; exact mul_le_mul_of_nonneg_left l.le p.le))
  rw [hu,smul_sub,smul_inv_smul₀ p.ne']
  abel

theorem Trace.tube (h : Trace B x v b) {ε : ℝ} (p : 0 < ε) :
    ∃ r : ℝ, 0 < r ∧ ∀ᶠ t in 𝓝[>] (0:ℝ), ∀ u : Space, dist u v < r →
      dist (B (x + t • u)) b < ε := by
  have a : {z : ℝ × Space | dist (B (x+z.1 • z.2)) b < ε} ∈ 𝓝[>] 0 ×ˢ 𝓝 v :=
    Metric.tendsto_nhds.mp h ε p
  obtain ⟨S,e,D,w,q⟩ := mem_prod_iff.mp a
  obtain ⟨r,pr,sub⟩ := Metric.mem_nhds_iff.mp w
  refine ⟨r,pr,?_⟩
  filter_upwards [e] with t ht u hu
  exact q (a:=(t,u)) ⟨ht,sub (mem_ball.mpr hu)⟩

theorem Trace.ball (h : Trace B x v b) {ε : ℝ} (p : 0 < ε) :
    ∀ᶠ t in 𝓝[>] (0:ℝ), ∀ y : Space, ‖x + t • v - y‖ < t^2 → ‖B y - b‖ ≤ ε := by
  obtain ⟨r,pr,e⟩ := h.tube p
  filter_upwards [e,short_time,mem_nhdsWithin_of_mem_nhds (gt_mem_nhds pr)] with t ht pt tr y hy
  have q := ray_near _ rfl pt.1 tr hy
  have k := ht _ q.1
  rw [q.2,dist_eq_norm] at k
  exact k.le

end Prompt
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
