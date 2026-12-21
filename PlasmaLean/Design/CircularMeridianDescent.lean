/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMeridianPrimitive
public import PlasmaLean.Design.CircularMeridianLift
public import PlasmaLean.Design.CircularMeridianExact

/-! # Descent of the periodic primitive to the physical tube -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.CoilControl
open Real Fields Vacuum Set Topology Filter

variable {Ω : Set Space} {B : Space → Space} {δ μ : ℝ}

theorem physical_primitive (vac : VacuumField Ω B) (pos : 0 < δ) (bound : δ ≤ 1)
    (mem : ∀ φ x y, x^2 + y^2 < δ^2 → Axis.position φ x y ∈ Ω)
    (zero : axisPeriod B = 0) :
    ∃ g : Space → ℝ, ∀ p ∈ tubeParams δ,
      HasFDerivAt g (innerSL ℝ (B (tubeChart p))) (tubeChart p) := by
  classical
  obtain ⟨f,df,per⟩ := tube_primitive vac pos mem zero
  have rad {p} (hp : p ∈ tubeParams δ) : 0 < 1+p.2.1 := by
    change p.2.1^2 + p.2.2^2 < δ^2 at hp
    nlinarith [sq_nonneg p.2.2, sq_nonneg (p.2.1+1)]
  let g := fun x => if hx : ∃ p ∈ tubeParams δ, tubeChart p = x then f hx.choose else 0
  have value (p) (hp : p ∈ tubeParams δ) : g (tubeChart p) = f p := by
    have he : ∃ q ∈ tubeParams δ, tubeChart q = tubeChart p := ⟨p,hp,rfl⟩
    rw [show g (tubeChart p) = f he.choose by unfold g; rw [dite_eq_left he]]
    obtain ⟨h,n,e⟩ := tube_fiber (rad hp) (rad he.choose_spec.1) he.choose_spec.2.symm
    have periodic : Function.Periodic (fun a => f (a,p.2)) (2*π) :=
      fun a => per a p.2.1 p.2.2 hp
    have q : he.choose = (p.1 + n • (2*π),p.2) := Prod.ext e h.symm
    rw [q]
    exact periodic.zsmul n p.1
  refine ⟨g,?_⟩
  intro p hp
  obtain ⟨u,eq,du,right⟩ := tube_lift p (rad hp)
  have localEq : g =ᶠ[𝓝 (tubeChart p)] f ∘ u := by
    filter_upwards [right,du.continuousAt.eventually
      ((tube_open δ).eventually_mem (show u (tubeChart p) ∈ tubeParams δ by rwa [eq]))]
      with x hx h
    exact (congrArg g hx.symm).trans (value _ h)
  have dif := (tube_smooth.differentiable (by norm_num) p).hasFDerivAt
  have comp : HasFDerivAt (tubeChart ∘ u)
      ((fderiv ℝ tubeChart p).comp (fderiv ℝ u (tubeChart p))) (tubeChart p) :=
    HasFDerivAt.comp _ (by rw [eq]; exact dif) du.hasFDerivAt
  have inv := comp.unique ((hasFDerivAt_id _).congr_of_eventuallyEq right)
  have d : HasFDerivAt (f ∘ u)
      (((innerSL ℝ (B (tubeChart p))).comp (fderiv ℝ tubeChart p)).comp
        (fderiv ℝ u (tubeChart p))) (tubeChart p) :=
    HasFDerivAt.comp _ (by rw [eq]; exact df p hp) du.hasFDerivAt
  rw [ContinuousLinearMap.comp_assoc,inv,ContinuousLinearMap.comp_id] at d
  exact d.congr_of_eventuallyEq localEq

theorem subtract_primitive (vac : VacuumField Ω B) (pos : 0 < δ) (bound : δ ≤ 1)
    (mem : ∀ φ x y, x^2 + y^2 < δ^2 → Axis.position φ x y ∈ Ω) (hp : 0 < μ) :
    let I := axisPeriod B / axisPeriod (linkField μ 1)
    ∃ g : Space → ℝ, ∀ p ∈ tubeParams δ,
      HasFDerivAt g (innerSL ℝ ((B - linkField μ I) (tubeChart p))) (tubeChart p) := by
  let U := Ω ∩ (range link)ᶜ
  have vu : VacuumField U B :=
    ⟨vac.isOpen.inter (link_vacuum μ 1).isOpen,vac.contDiffOn.mono inter_subset_left,
      fun x h => vac.div_eq_zero x h.1,fun x h => vac.curl_eq_zero x h.1⟩
  have inside (φ x y : ℝ) (h : x^2 + y^2 < δ^2) : Axis.position φ x y ∈ U := by
    refine ⟨mem _ _ _ h,link_off (t := φ) ?_⟩
    have sq := Construction.Flow.PhaseData.axis_dist_sq φ φ (x,y)
    simp only [dist_eq_norm,sub_self,cos_zero,mul_zero,add_zero] at sq
    nlinarith
  have axis (φ : ℝ) : Axis.circle φ ∈ U := by
    simpa [Axis.position] using inside φ 0 0 (by simp [sq_pos_of_pos pos])
  obtain ⟨v,z⟩ := subtract_link_explicit vu inter_subset_right axis hp
  exact physical_primitive v pos bound inside z

end PlasmaLean.Circular.CoilControl
