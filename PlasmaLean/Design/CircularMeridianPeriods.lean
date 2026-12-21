/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMeridianThin
public import PlasmaLean.Design.CircularMeridianAxis
public import PlasmaLean.Design.CircularMeridianContract

/-! # Meridian periods on both cycles of a cylindrical torus -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.CoilControl
open Set Filter Topology Fields MeasureTheory Real Vacuum Forms Axis Construction.Flow
open scoped ContDiff Interval

variable {R z : ℝ → ℝ → ℝ} {μ : ℝ}

theorem link_periods (tor : PeriodicC2Torus R z) (thin : Thin R z) (μ I θ φ : ℝ) :
    poloidalPeriod (linkField μ I) R z φ = 0 ∧
    toroidalPeriod (linkField μ I) R z θ = axisPeriod (linkField μ I) := by
  have vac : VacuumField (range link)ᶜ (linkField μ I) := link_vacuum μ I
  have tube : ∀ (x : Space) (t : ℝ), ‖x - circle t‖ < 1 → x ∈ (range link)ᶜ :=
    fun _ _ h => link_off h
  have dc := tor.contDiff_torusMap
  have df := dc.differentiable (by norm_num)
  constructor
  · let f := fun t => torusMap R z (t,φ)
    have eq := contract_period (f := f) (a := fun _ => φ) vac tube
      (dc.comp (contDiff_id.prodMk contDiff_const)) contDiff_const
      (fun t => by simpa [f] using tor.torusMap_add_θ (t,φ)) (fun _ => rfl) (fun t => thin (t,φ))
    simp only [deriv_const',inner_zero_right,intervalIntegral.integral_zero] at eq
    refine Eq.trans ?_ eq
    apply intervalIntegral.integral_congr
    intro t _
    have p : HasDerivAt (fun s : ℝ => (s,φ)) (1,0) t :=
      (hasDerivAt_id' t).prodMk (hasDerivAt_const t φ)
    have d : HasDerivAt f (fderiv ℝ (torusMap R z) (t,φ) (1,0)) t :=
      (df (t,φ)).hasFDerivAt.comp_hasDerivAt (l := torusMap R z) t p
    dsimp only
    rw [d.deriv]
    rfl
  · let f := fun t => torusMap R z (θ,t)
    have eq := contract_period (f := f) (a := id) vac tube
      (dc.comp (contDiff_const.prodMk contDiff_id)) contDiff_id
      (fun t => by simpa [f] using tor.torusMap_add_φ (θ,t))
      (fun t => by simp [circle]) (fun t => thin (θ,t))
    have e : deriv circle = tangent := funext fun t => (circle_deriv t).deriv
    change _ = (∫ t in (0:ℝ)..2*π, inner ℝ (linkField μ I (circle t)) (deriv circle t)) at eq
    rw [e] at eq
    refine Eq.trans ?_ eq
    apply intervalIntegral.integral_congr
    intro t _
    have p : HasDerivAt (fun s : ℝ => (θ,s)) (0,1) t :=
      (hasDerivAt_const t θ).prodMk (hasDerivAt_id' t)
    have d : HasDerivAt f (fderiv ℝ (torusMap R z) (θ,t) (0,1)) t :=
      (df (θ,t)).hasFDerivAt.comp_hasDerivAt (l := torusMap R z) t p
    dsimp only
    rw [d.deriv]
    rfl


theorem link_potential (tor : PeriodicC2Torus R z) (thin : Thin R z) (μ I : ℝ) :
    ∃ g : ℝ × ℝ → ℝ, ContDiff ℝ 1 g ∧
      (∀ p, g (p + (2*π,0)) = g p) ∧ (∀ p, g (p + (0,2*π)) = g p) ∧
      ∀ p, torusForm (linkField μ I) R z p =
        fderiv ℝ g p + (axisPeriod (linkField μ I)/(2*π)) • ContinuousLinearMap.snd ℝ ℝ ℝ := by
  have vac : VacuumField (range link)ᶜ (linkField μ I) := link_vacuum μ I
  have mem (p) := link_off (thin p)
  obtain ⟨g,pg,qg,dg⟩ := tor.exists_periodic_potential_of_curl_eq_zero vac.isOpen
    (vac.contDiffOn.of_le (by norm_num)) vac.curl_eq_zero mem 0 0
  obtain ⟨pl,tl⟩ := link_periods tor thin μ I 0 0
  simp only [pl,tl,zero_div,zero_smul,sub_zero] at dg
  have ct := tor.continuous_torusForm (B := linkField μ I) fun p =>
    vac.contDiffOn.continuousOn.continuousAt (vac.isOpen.mem_nhds (mem p))
  refine ⟨g,?_,pg,qg,fun p => ?_⟩
  · rw [contDiff_one_iff_fderiv]
    refine ⟨fun p => (dg p).differentiableAt,?_⟩
    rw [show fderiv ℝ g = _ from funext fun p => (dg p).fderiv]
    exact ct.sub continuous_const
  · rw [(dg p).fderiv,sub_add_cancel]

end PlasmaLean.Circular.CoilControl
