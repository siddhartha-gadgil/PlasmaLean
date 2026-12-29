/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedAngularNormal

/-! # Spatial differentiation under the full six-species momentum integral -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
open Fields MeasureTheory Set Filter Topology Metric
open Bath.Burn Bath.Burn.Rel
open scoped NNReal ENNReal ContDiff RealInnerProductSpace

open Layer
namespace Matched

namespace Resolved.Onset.Velocity
open Flight.Species Kernel
variable {l : ℝ}

open Average InnerProductSpace
variable {q P Rₘ C : ℝ} {j : Space} {S : Space →ₗ[ℝ] Space}
  {a : Preparation} {c N : ℝ} {z : Zone a c N}
  {f : Flight.Species.Seed (charges q)}

open Angular RelBackground
variable {F : Flight.Species.Phase → ℝ} {G : Flight.Species.Momentum → Space}


open Vacuum Fields.QSRank

def moment (F : Flight.Species.Phase → ℝ) (G : Flight.Species.Momentum → Space)
    (x : Space) := ∫ p, F (x,p) • G p ∂Flight.Species.μ

def derivativeRow (F : Flight.Species.Phase → ℝ) (G : Flight.Species.Momentum → Space)
    (x : Space) (p : Flight.Species.Momentum) :=
  ((derivative F (x,p)).comp (ContinuousLinearMap.inl ℝ Space Space)).smulRight (G p)

theorem derivativeRow_cont (a : TestProfile F) (g : Continuous G) :
    Continuous (Function.uncurry (derivativeRow F G)) :=
  ((ContinuousLinearMap.smulRightL ℝ ℝ ℝ Space Space).continuous.comp
    (a.derivative_cont.clm_comp continuous_const)).clm_apply (g.comp continuous_snd)

theorem moment_diff (a : TestProfile F) (g : Continuous G) (x : Space) :
    Integrable (derivativeRow F G x) Flight.Species.μ ∧
      HasFDerivAt (moment F G) (∫ p, derivativeRow F G x p ∂Flight.Species.μ) x := by
  let D := derivativeRow F G
  let H := fun x p => F (x,p) • G p
  have c := derivativeRow_cont a g
  have u (x : Space) : Continuous (D x) :=
    c.comp (continuous_const.prodMk continuous_id)
  have k : HasCompactSupport (Function.uncurry D) := by
    apply HasCompactSupport.intro a.derivative_compact.isCompact
    intro z h
    have w := image_eq_zero_of_notMem_tsupport h
    simp [Function.uncurry,D,derivativeRow,w]
  have v (x : Space) : Integrable (H x) Flight.Species.μ := by
    have y : Continuous (H x) :=
      (a.continuous.comp (continuous_const.prodMk continuous_id)).smul g
    apply y.integrable_of_hasCompactSupport
    apply HasCompactSupport.intro (a.compact.isCompact.image continuous_snd)
    intro p i
    have j : (x,p) ∉ tsupport F := fun m => i ⟨_,m,rfl⟩
    simp [H,image_eq_zero_of_notMem_tsupport j]

  let K := Prod.snd '' tsupport (Function.uncurry D)
  have b : IsCompact K := k.isCompact.image continuous_snd
  have j (x : Space) (p : Flight.Species.Momentum) (h : p ∉ K) : D x p = 0 :=
    image_eq_zero_of_notMem_tsupport (f:=Function.uncurry D) (x:=(x,p)) (fun m => h ⟨_,m,rfl⟩)
  have i : Integrable (D x) Flight.Species.μ :=
    (u x).integrable_of_hasCompactSupport <| HasCompactSupport.intro b (j x)
  obtain ⟨B,w⟩ := k.exists_bound_of_continuous c
  refine ⟨i,hasFDerivAt_integral_of_dominated_of_fderiv_le
    (μ:=Flight.Species.μ) (F:=H) (F':=D) (bound:=K.indicator (fun _ => B))
    univ_mem (Eventually.of_forall fun z => (v z).aestronglyMeasurable) (v x)
    i.aestronglyMeasurable ?_ ?_ ?_⟩
  · filter_upwards with p z _
    by_cases h : p ∈ K
    · rw [indicator_of_mem h]
      exact w (z,p)
    rw [indicator_of_notMem h,j z p h,norm_zero]
  · exact (integrable_indicator_iff b.measurableSet).mpr
      (integrableOn_const b.measure_lt_top.ne)
  filter_upwards with p z _
  have d : HasFDerivAt (fun t => (t,p.2)) (ContinuousLinearMap.inl ℝ Space Space) z :=
    (hasFDerivAt_id z).prodMk (hasFDerivAt_const (𝕜:=ℝ) p.2 z)
  exact (((a.smooth p.1).differentiable one_ne_zero _).hasFDerivAt.comp z d).smul_const (G p)

theorem moment_div (a : TestProfile F) (g : Continuous G) (x : Space) :
    fieldDiv (moment F G) x =
      ∫ p, derivative F (x,p) (G p,0) ∂Flight.Species.μ := by
  obtain ⟨i,d⟩ := moment_diff a g x
  change RelBackground.traceMap (fderiv ℝ (moment F G) x) = _
  rw [d.fderiv,← RelBackground.traceMap.integral_comp_comm i]
  simp only [derivativeRow,trace_one,ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.inl_apply]

end Resolved.Onset.Velocity

end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
