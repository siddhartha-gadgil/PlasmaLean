/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularShellFluxLift

/-! # Preservation of zero circulation under reparametrization -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist

open Set Filter Topology Fields Real
open PolynomialField Vacuum Design.RationalStellarator Rotation
open Harmonic Axis Control Forms Contract
open scoped RealInnerProductSpace

open Stress

variable {R z A b : ℝ → ℝ → ℝ} {W : Space → Space} {U : Set Space}

theorem meridian_eq (i : EmbeddedTorus R z) (W : Space → Space) :
    meridional (torusMap R z) W 0 = ∫ t in (0:ℝ)..2*π,
      inner ℝ (W (torusMap R z (t,0))) (deriv (fun y => torusMap R z (y,0)) t) := by
  apply intervalIntegral.integral_congr
  intro t _
  have line : HasDerivAt (fun y : ℝ => (y,(0:ℝ))) ((1,0) : Plane) t :=
    (hasDerivAt_id' _).prodMk (hasDerivAt_const _ _)
  have dk := (i.toPeriodicC2Torus.contDiff_torusMap.differentiable (by norm_num)
    (t,0)).hasFDerivAt
  have dr : HasDerivAt (fun y => torusMap R z (y,0))
      (fderiv ℝ (torusMap R z) (t,0) (1,0)) t :=
    dk.comp_hasDerivAt (f := fun y : ℝ => (y,(0:ℝ))) t line
  dsimp only
  rw [dr.deriv]

theorem flux_equal (i : EmbeddedTorus R z) (o : EmbeddedTorus A b)
    (eq : range (torusMap R z) = range (torusMap A b))
    (dom : range (torusMap R z) ⊆ domain) (vac : VacuumField U W)
    (sub : range (torusMap R z) ⊆ U) (zero : meridional (torusMap R z) W 0 = 0) :
    meridional (torusMap A b) W 0 = 0 := by
  obtain ⟨g,px,py,d⟩ := i.toPeriodicC2Torus.exists_periodic_potential_of_curl_eq_zero
    vac.isOpen (vac.contDiffOn.of_le (by norm_num)) vac.curl_eq_zero
    (fun q => sub (mem_range_self q)) 0 0
  obtain ⟨f,fe⟩ := shell_descend i px py
  have zg : poloidalPeriod W R z 0 = 0 := zero
  simp only [zg,zero_div,zero_smul,sub_zero] at d
  let Y := fun t : ℝ => torusMap A b (t,0)
  have cy : ContDiff ℝ 2 Y :=
    o.toPeriodicC2Torus.contDiff_torusMap.comp (f := fun t : ℝ => (t,0)) (by fun_prop)
  have inc : range Y ⊆ range (torusMap R z) := by
    rw [eq]
    rintro _ ⟨t,rfl⟩
    exact ⟨(t,0),rfl⟩
  have der (p : ℝ) : HasDerivAt (f ∘ Y) (inner ℝ (W (Y p)) (deriv Y p)) p := by
    obtain ⟨H,dh,e⟩ := shell_lift i inc p (cy.differentiable (by norm_num) p)
    have zero : ∀ᶠ y in 𝓝 p, torusMap R z (H y) 1 = 0 := by
      filter_upwards [e] with y hy
      rw [show torusMap R z (H y) = Y y from hy]
      simp [Y,torusMap,cylPoint]
    have angle := shell_lift_angle dh zero dom
    have dk := (i.toPeriodicC2Torus.contDiff_torusMap.differentiable (by norm_num) (H p))
      |>.hasFDerivAt
    have dy := ((dk.comp_hasDerivAt p dh.hasDerivAt).congr_of_eventuallyEq e.symm).deriv
    have dg := (d (H p)).comp_hasDerivAt p dh.hasDerivAt
    rw [dy,← e.self_of_nhds]
    change HasDerivAt (g ∘ H) (torusForm W R z (H p) (deriv H p) -
      (toroidalPeriod W R z 0 / (2*π)) • (deriv H p).2) p at dg
    rw [angle,smul_zero,sub_zero] at dg
    apply dg.congr_of_eventuallyEq
    filter_upwards [e] with y hy
    rw [Function.comp_apply,Function.comp_apply,← hy,Function.comp_apply,fe]
  have cw : Continuous (W ∘ Y) := continuous_iff_continuousAt.mpr fun p =>
    (vac.analyticOnNhd _ (sub (inc (mem_range_self p)))).continuousAt.comp cy.continuous.continuousAt
  have ci : Continuous (fun t => inner ℝ (W (Y t)) (deriv Y t)) :=
    cw.inner (cy.continuous_deriv (by norm_num))
  have per : Y (2*π) = Y 0 := by
    simpa [Y,Prod.mk_add_mk] using o.periodicTorus.torusMap_add_θ (0,0)
  rw [meridian_eq o]
  exact (intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => der t)
    (ci.intervalIntegrable 0 (2*π))).trans (by simp [per])

end PlasmaLean.Circular.Construction.Flow.Persist
