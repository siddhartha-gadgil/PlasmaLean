/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelColumnKatoSpace

/-! # Fixed-width convex tests for the planar comparison -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Column.Change.Kato
open Fields MeasureTheory Set Filter Topology Metric Real Planar
open scoped RealInnerProductSpace ContDiff
open Rel.Kernel Rel.Kernel.Local Rel.Kernel.Local.Reaction Flight Flight.Species

variable {T R : ℝ} {f g : ℝ → ℝ}

theorem smooth_trace (t : 0 ≤ T) (a : ContDiff ℝ 1 f) :
    Trace T (f 0) f (deriv f) := by
  have c := a.continuous_deriv le_rfl
  obtain ⟨B,b⟩ := (isCompact_Icc (a:=(0:ℝ)) (b:=T)).exists_bound_of_continuousOn c.continuousOn
  refine ⟨t,c.continuousOn.integrableOn_Icc.mono_set Ioc_subset_Icc_self,
    ⟨max 0 B,le_max_left _ _,?_⟩,?_⟩
  · filter_upwards [ae_restrict_mem measurableSet_Ioc] with s h
    exact (b s (Ioc_subset_Icc_self h)).trans (le_max_right _ _)
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with s h
  rw [representative,prefixIntegral,← intervalIntegral.integral_of_le h.1.le,
    intervalIntegral.integral_deriv_eq_sub (fun u _ => a.differentiable one_ne_zero u)
      (c.intervalIntegrable _ _)]
  ring

theorem temporal {x : ℝ} (a : Trace T x f g) (p : 0 < R) {ψ H : ℝ → ℝ}
    (c : ContDiff ℝ 1 ψ) (m : 0 ≤ ψ T) (h : ContDiff ℝ 1 H) :
    -(ψ 0 * phi R (x - H 0)) ≤
      ∫ t in Ioc 0 T, deriv ψ t * phi R (f t-H t) +
        ψ t * (n R (f t-H t) * (g t-deriv H t)) := by
  have j := (smooth_trace a.time h).pair a (functional_diff c (phi_one p) 1)
  simp only at j
  simp_rw [functional_deriv c (phi_one p) (phi_d p)] at j
  simp only [functional,div_one] at j
  rw [j.2]
  exact neg_le_sub_iff_le_add.mpr (le_add_of_nonneg_left (mul_nonneg m
    (phi_pos p (representative x g T - representative (H 0) (deriv H) T)).le))

def dt (H : ℝ → Y → ℝ) (t : ℝ) (x : Y) := deriv (fun s => H s x) t

variable {H : ℝ → Y → ℝ}

theorem slice_time (c : ContDiff ℝ 1 (Function.uncurry H)) (x : Y) :
    ContDiff ℝ 1 (fun s => H s x) := c.comp (contDiff_id.prodMk contDiff_const)

theorem slice_space (c : ContDiff ℝ 1 (Function.uncurry H)) (t : ℝ) :
    ContDiff ℝ 1 (H t) := c.comp (contDiff_const.prodMk contDiff_id)

theorem dt_cont (c : ContDiff ℝ 1 (Function.uncurry H)) :
    Continuous (Function.uncurry (dt H)) := by
  have w : Function.uncurry (dt H) = fun z => fderiv ℝ (Function.uncurry H) z (1,0) := by
    funext z
    exact (((c.differentiable one_ne_zero z).hasFDerivAt.comp_hasDerivAt z.1
      ((hasDerivAt_id' z.1).prodMk (hasDerivAt_const z.1 z.2))).deriv)
  rw [w]
  exact (c.continuous_fderiv one_ne_zero).clm_apply continuous_const

theorem confined {W : Type} [MeasurableSpace W] [TopologicalSpace W] [BorelSpace W]
    {g : ℝ → Y → W} (c : Continuous (Function.uncurry g)) : Confined T g :=
  ⟨c.measurable, fun _ k => ⟨_,(isCompact_Icc.prod k).image c,fun t h x l => ⟨(t,x),⟨h,l⟩,rfl⟩⟩⟩

end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Column.Change.Kato
