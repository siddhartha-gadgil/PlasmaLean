/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedAngularProject

/-! # Transport continuity for a spatially varying launch magnetic field -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
open Fields MeasureTheory Set Filter Topology Metric
open Bath.Burn Bath.Burn.Rel
open scoped NNReal ENNReal ContDiff RealInnerProductSpace

open Layer
namespace Matched

open Flight Flight.Species Kernel
open Rel.Mild Rel.Mild.Pulse
open RelJump
open scoped Classical
namespace Resolved.Angular

open Bath (Turn turn angularFactor angularStep turnLinear)

variable {F G : Phase → ℝ} {e R A B : ℝ} {D H I : Space → Space}


theorem static_bound {C : Set Phase} (e : ℝ) (i : Continuous I)
    (f : TestProfile F) (g : TestProfile G)
    (a : ∀ z ∉ C, derivative F z = 0) (b : ∀ z ∉ C, derivative G z = 0)
    (p : 0 ≤ A) (h : ∀ z ∈ C, ‖drift e 0 I z‖ ≤ A) :
    eLpNorm (advect e 0 I F - advect e 0 I G) 2 ν ≤
      ENNReal.ofReal A * eLpNorm (derivative F - derivative G) 2 ν := by
  have m := f.derivative_mem.sub g.derivative_mem
  have d := (f.advect_mem e continuous_zero i).sub (g.advect_mem e continuous_zero i)
  rw [← eLpNorm_norm _ m.aestronglyMeasurable,
    ← Real.eNorm_of_nonneg p,← eLpNorm_const_smul]
  apply eLpNorm_mono d.aestronglyMeasurable
  intro z
  by_cases u : z ∈ C
  · simp only [advect,Pi.sub_apply,Pi.smul_apply,smul_eq_mul,Real.norm_eq_abs,
      abs_mul,abs_of_nonneg p,abs_of_nonneg (norm_nonneg _)]
    rw [← Real.norm_eq_abs,mul_comm]
    exact ((derivative F z - derivative G z).le_opNorm _).trans
      (mul_le_mul_of_nonneg_left (h z u) (norm_nonneg _))
  · simp [advect,a z u,b z u]

variable {a : Preparation} {c q C K : ℝ} {Ω : Set Space}
  {x : Zone a c 1} {W : Data}
  (l : SpatialLaunch x q R C K Ω W)
  {α : Fin 6 → ℝ} (p : ∀ i, 0 ≤ α i)
include l p

theorem static_strong (i : Continuous I) :
    Tendsto (fun s => eLpNorm
      (advect q 0 I (angular x q W (fun i r => α i/r^3) s) -
       advect q 0 I (launch x q W)) 2 ν) (𝓝[>] 0) (𝓝 0) := by
  obtain ⟨A,_,h⟩ := angular_cylinder l
  obtain ⟨B,b⟩ := (cylinder_compact A R).exists_bound_of_continuousOn
    (drift_continuous q continuous_zero i).continuousOn
  have y := ENNReal.Tendsto.const_mul (derivative_strong l p)
    (Or.inr (ENNReal.ofReal_ne_top (r:=|B|)))
  rw [mul_zero] at y
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le'
    tendsto_const_nhds y (Eventually.of_forall fun _ => bot_le) ?_
  filter_upwards [self_mem_nhdsWithin] with s hs
  refine static_bound q i (angular_test l p hs) (launch_test l)
    (fun _ m => (h _ _ _ m).2) ?_ (abs_nonneg B) (fun _ m => (b _ m).trans (le_abs_self B))
  intro z hz
  have v := (h (fun _ _ => 0) 0 z hz).2
  rwa [angular_zero] at v

theorem static_near (i : Continuous I) {b : ℝ} (v : 0 < b) :
    ∀ᶠ s in 𝓝[>] (0:ℝ), Bound
      (advect q 0 I (angular x q W (fun i r => α i/r^3) s) - advect q 0 I (launch x q W)) b := by
  apply Bound.exists_of_continuous _ (static_strong l p i) v
  filter_upwards [self_mem_nhdsWithin] with s hs
  exact ((angular_test l p hs).advect_mem _ continuous_zero i).sub
    ((launch_test l).advect_mem _ continuous_zero i)

end Resolved.Angular

end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
