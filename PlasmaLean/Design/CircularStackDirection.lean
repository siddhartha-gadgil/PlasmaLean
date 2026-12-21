/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMeridianPairing
public import PlasmaLean.Sanity.Vacuum

/-! # Cartesian derivatives preserve the analytic vacuum equations -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.CoilControl
open Set Filter Topology Fields MeasureTheory Real
open scoped ContDiff Interval

open Vacuum

variable {Ω : Set Space} {B : Space → Space}

def directional (B : Space → Space) (v x : Space) := fderiv ℝ B x v

theorem analytic_direction (an : AnalyticOnNhd ℝ B Ω) (v : Space) :
    AnalyticOnNhd ℝ (directional B v) Ω :=
  fun x hx => ((ContinuousLinearMap.apply ℝ Space v).analyticAt _).comp (an x hx).fderiv

private theorem direction_zero {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (an : AnalyticOnNhd ℝ B Ω) (op : IsOpen Ω) (L : (Space →L[ℝ] Space) →L[ℝ] E)
    (eq : ∀ x ∈ Ω, L (fderiv ℝ B x) = 0) (v x : Space) (hx : x ∈ Ω) :
    L (fderiv ℝ (directional B v) x) = 0 := by
  have d := (an x hx).fderiv.differentiableAt.hasFDerivAt
  have sym := ((an x hx).contDiffAt (n := 2)).isSymmSndFDerivAt
    (by rw [minSmoothness_of_isRCLikeNormedField])
  have e : fderiv ℝ (directional B v) x = fderiv ℝ (fderiv ℝ B) x v := by
    change fderiv ℝ ((ContinuousLinearMap.apply ℝ Space v) ∘ fderiv ℝ B) x = _
    rw [(((ContinuousLinearMap.apply ℝ Space v).hasFDerivAt).comp x d).fderiv]
    exact ContinuousLinearMap.ext fun u => sym.eq u v
  have z : L ∘ fderiv ℝ B =ᶠ[𝓝 x] fun _ => 0 :=
    (op.eventually_mem hx).mono fun y hy => eq y hy
  have h := (L.hasFDerivAt.comp x d).unique ((hasFDerivAt_const (0 : E) x).congr_of_eventuallyEq z)
  rw [e]
  exact DFunLike.congr_fun h v

theorem vacuum_direction (an : AnalyticOnNhd ℝ B Ω) (vac : VacuumField Ω B) (v : Space) :
    VacuumField Ω (directional B v) := by
  refine ⟨vac.isOpen,fun x hx => (analytic_direction an v x hx).contDiffAt.contDiffWithinAt,?_,?_⟩
  · intro x hx
    rw [fieldDiv,Sanity.divOp_eq_divergence]
    apply direction_zero an vac.isOpen divergenceCLM _ v x hx
    intro y hy
    simpa only [fieldDiv,Sanity.divOp_eq_divergence,divergence] using vac.div_eq_zero y hy
  · intro x hx
    rw [fieldCurl,Sanity.curlOp_eq_curl]
    apply direction_zero an vac.isOpen curlCLM _ v x hx
    intro y hy
    simpa only [fieldCurl,Sanity.curlOp_eq_curl,curl] using vac.curl_eq_zero y hy

end PlasmaLean.Circular.CoilControl
