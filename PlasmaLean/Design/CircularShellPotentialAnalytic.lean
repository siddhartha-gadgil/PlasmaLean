/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularShellDomains

/-! # Analytic potentials from analytic differentials -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow
open Set Filter Topology Fields MeasureTheory Real
open scoped Interval
open PolynomialField Vacuum Design.RationalStellarator Real Rotation
open Harmonic Axis Control Forms Contract CircleEquation
open PlasmaLean.Circular.CoilControl.Newton

namespace Persist
open Metric

open Picard

theorem analytic_primitive {F : Plane → ℝ} {A : Plane → Plane →L[ℝ] ℝ}
    (d : ∀ p, HasFDerivAt F (A p) p) (a : AnalyticOnNhd ℝ A univ) :
    AnalyticOnNhd ℝ F univ := by
  intro p _
  let H := fun y : Plane × Plane => A y.1 y.2
  have ah : AnalyticAt ℝ H (p,0) := by
    have da : ContDiff ℝ ⊤ A := a.contDiff
    exact ((da.comp contDiff_fst).clm_apply contDiff_snd).contDiffAt.analyticAt
  obtain ⟨S,as,eval⟩ := superpose ah
  obtain ⟨J,integ⟩ := integration ℝ
  let L : Plane →ₗ[ℝ] C(I,Plane × Plane) := {
    toFun := fun v => ⟨fun t => ((t:ℝ) • v,v), by fun_prop⟩
    map_add' := by intros; ext <;> simp [smul_add]
    map_smul' := by
      intro r v
      apply ContinuousMap.ext
      intro t
      exact Prod.ext (smul_comm (t:ℝ) r v) rfl }
  let M := L.toContinuousLinearMap
  let G := fun y => ContinuousMap.const I (p,(0:Plane)) + M (y-p)
  have ag : AnalyticAt ℝ G p := analyticAt_const.add ((M.analyticAt _).comp
    (f := fun y => y-p) (analyticAt_id.sub analyticAt_const))
  have g0 : G p = ContinuousMap.const I (p,0) := by simp [G]
  have s := as.comp_of_eq ag g0
  let u : I := ⟨1,by simp [I]⟩
  let v : I := ⟨0,by simp [I]⟩
  have an : AnalyticAt ℝ (fun y => F p + J (S (G y)) u) p :=
    analyticAt_const.add (((ContinuousMap.evalCLM ℝ (M := ℝ) u).analyticAt _).comp
      ((J.analyticAt _).comp s))
  apply an.congr
  have tg := ag.continuousAt.tendsto
  rw [g0] at tg
  filter_upwards [tg.eventually eval] with y hy
  obtain ⟨zero,g,eq,dg⟩ := integ (S (G y))
  let f := fun t : ℝ => F (p + t • (y-p)) - g t
  have df (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) : HasDerivAt f 0 t := by
    have l : HasDerivAt (fun t : ℝ => p + t • (y-p)) (y-p) t := by
      simpa using (((hasDerivAt_id' t).smul_const (y-p)).const_add p)
    have ds := (d _).comp_hasDerivAt t l
    have du : HasDerivAt g (A (p+t • (y-p)) (y-p)) t := by
      have e := dg ⟨t,ht⟩
      rw [hy] at e
      change HasDerivAt g (A (p+t • (y-p)) (0+(y-p))) t at e
      rwa [zero_add] at e
    simpa only [sub_self] using! ds.sub du
  obtain ⟨t,ht,e⟩ := exists_deriv_eq_slope f zero_lt_one
    (fun t ht => (df t ht).continuousAt.continuousWithinAt)
    (fun t ht => (df t (Ioo_subset_Icc_self ht)).differentiableAt.differentiableWithinAt)
  rw [(df t (Ioo_subset_Icc_self ht)).deriv] at e
  have z : g 0 = 0 := (eq v).trans zero
  have one : g 1 = J (S (G y)) u := eq u
  simp [f,z,one] at e
  linarith

end Persist
end PlasmaLean.Circular.Construction.Flow
