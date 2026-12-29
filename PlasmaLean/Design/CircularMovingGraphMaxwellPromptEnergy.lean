/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphMaxwellPromptIsotropic

/-! # Electric energy and magnetic displacement at the release of two sheets -/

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

variable {U : State} {B : Space → Space} {A : ℝ → Space → Space} {i o : Face}

/-- A family of localized detectors accurate in the energy norm.
It suffices to resolve `U` where the free disturbance is nonzero. -/
def Resolves (U : State) (A : ℝ → Space → Space) : Prop :=
  ∀ᶠ t in 𝓝[>] (0:ℝ), ∃ V W : State, (∀ᵐ x, V x = magnetic (A t x)) ∧
    ‖W - V‖ ≤ t ∧ inner ℂ (U - free t U) U = inner ℂ (U - free t U) W

theorem Data.deficit_limit (d : Data U B i o) (a : Tests A)
    (l : i.Traces A) (r : o.Traces A) (h : Resolves U A) :
    Tendsto (fun t => deficit U t / t) (𝓝[>] 0) (𝓝 ((i.area + o.area)/2)) := by
  have z : Tendsto (fun t => ‖U - free t U‖) (𝓝[>] 0) (𝓝 0) := by
    have q := (tendsto_const_nhds (x:=U)).sub
      (((free_cont U).tendsto 0).mono_left (nhdsWithin_le_nhds (s:=Ioi (0:ℝ))))
    simpa only [free_zero,sub_self,norm_zero] using q.norm
  have v : Tendsto (fun t => deficit U t / t - response U B (A t) t / t)
      (𝓝[>] 0) (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds z
      (Eventually.of_forall fun _ => norm_nonneg _) ?_
    filter_upwards [h,short_time] with t ht pt
    obtain ⟨V,W,m,e,b⟩ := ht
    rw [response_pair d.state m,deficit,b,← sub_div,← Complex.sub_re,← inner_sub_right,
      Real.norm_eq_abs,abs_div,abs_of_pos pt.1,div_le_iff₀ pt.1]
    exact (Complex.abs_re_le_norm _).trans ((norm_inner_le_norm _ _).trans
      (mul_le_mul_of_nonneg_left e (norm_nonneg _)))
  simpa only [sub_add_cancel,zero_add] using v.add (d.response_limit a l r)

/-- Initial energy slopes in Maxwell units. Both energies have a factor
one half. The magnetic term is the energy of the difference field. -/
theorem Data.both (d : Data U B i o) (a : Tests A)
    (l : i.Traces A) (r : o.Traces A) (h : Resolves U A)
    {g : ℝ → State} (c : Continuous g) :
    Tendsto (fun t => ‖electric (forced U g t)‖ ^ 2 / 2 / t)
      (𝓝[>] 0) (𝓝 ((i.area+o.area)/4)) ∧
    Tendsto (fun t => ‖induction (forced U g t) - induction U‖ ^ 2 / 2 / t)
      (𝓝[>] 0) (𝓝 ((i.area+o.area)/4)) := by
  have z := forced_slope (magnetic_parity d.state) (d.deficit_limit a l r h) c
  rw [show (i.area+o.area)/4 = (i.area+o.area)/2/2 by ring]
  exact ⟨(z.1.div_const 2).congr' (Eventually.of_forall fun _ => div_right_comm ..),
    (z.2.div_const 2).congr' (Eventually.of_forall fun _ => div_right_comm ..)⟩

end Prompt
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
