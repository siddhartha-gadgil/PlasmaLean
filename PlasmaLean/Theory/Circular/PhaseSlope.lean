/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Theory.Circular.PhaseForce
import Mathlib.Tactic.Ring

/-! # The phase slope and its tangency to the action at zero scale -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular
open Set Filter Topology MeasureTheory Real

def phaseCurl (Q : ℝ × ℝ × (ℝ × ℝ) → (ℝ × ℝ) →L[ℝ] ℝ) (p : ℝ × ℝ × (ℝ × ℝ)) :=
  fderiv ℝ Q p (0,0,(1,0)) (0,1) - fderiv ℝ Q p (0,0,(0,1)) (1,0)

def phaseSlope (B : ℝ × ℝ × (ℝ × ℝ) → ℝ) (Q : ℝ × ℝ × (ℝ × ℝ) → (ℝ × ℝ) →L[ℝ] ℝ)
    (ρ : ℝ × ℝ → ℝ) (p : ℝ × ℝ × ℝ × (ℝ × ℝ)) :=
  let x := (p.1,p.2.2)
  let P := phaseForce B Q x
  ((ρ x.2.2 + p.2.1 * phaseCurl Q x)⁻¹) • (P (0,1), -P (1,0))

variable {B : ℝ × ℝ × (ℝ × ℝ) → ℝ} {Q : ℝ × ℝ × (ℝ × ℝ) → (ℝ × ℝ) →L[ℝ] ℝ}
  {ρ : ℝ × ℝ → ℝ} {a : ℝ}

theorem phaseSlope_smooth
    (cb : ∀ u ∈ Icc 0 (2*π), ∀ n : ℕ, ContDiffAt ℝ n B (u,a,0))
    (cq : ∀ u ∈ Icc 0 (2*π), ∀ n : ℕ, ContDiffAt ℝ n Q (u,a,0))
    (cr : ∀ n : ℕ, ContDiffAt ℝ n ρ 0) (hr : ρ 0 ≠ 0)
    (u : ℝ) (hu : u ∈ Icc 0 (2*π)) (n : ℕ) :
    ContDiffAt ℝ n (phaseSlope B Q ρ) (u,0,a,0) := by
  let X := fun p : ℝ × ℝ × ℝ × (ℝ × ℝ) => (p.1,p.2.2)
  let z : ℝ × ℝ × ℝ × (ℝ × ℝ) := (u,0,a,0)
  have cx : ContDiffAt ℝ n X z := by unfold X; fun_prop
  have pf := (phaseForce_smooth (cb u hu) (cq u hu) n).comp z cx
  have dq : ContDiffAt ℝ n (fderiv ℝ Q) (u,a,0) :=
    (cq u hu (n+1)).fderiv_right (by simp)
  have dc : ContDiffAt ℝ n (phaseCurl Q ∘ X) z := by
    apply ContDiffAt.comp z _ cx
    exact ((dq.clm_apply contDiffAt_const).clm_apply contDiffAt_const).sub
      ((dq.clm_apply contDiffAt_const).clm_apply contDiffAt_const)
  have dr := (cr n).comp z (f := fun p => (X p).2.2) (by unfold X; fun_prop)
  have de : ContDiffAt ℝ n (fun p => p.2.1) z := by fun_prop
  exact ((dr.add (de.mul dc)).inv (by simpa [X,z] using hr)).smul
    ((pf.clm_apply contDiffAt_const).prodMk (pf.clm_apply contDiffAt_const).neg)

theorem phaseSlope_average {J : ℝ × (ℝ × ℝ) → ℝ} {κ : ℝ}
    (cb : ∀ u ∈ Icc 0 (2*π), ∀ n : ℕ, ContDiffAt ℝ n B (u,a,0))
    (cq : ∀ u ∈ Icc 0 (2*π), ∀ n : ℕ, ContDiffAt ℝ n Q (u,a,0))
    (act : ∀ᶠ x in 𝓝 (a,(0:ℝ × ℝ)), (∫ u in 0..2*π, B (u,x)) = κ * J x)
    (per : ∀ᶠ x in 𝓝 (a,(0:ℝ × ℝ)), Q (0,x) = Q (2*π,x)) (hk : κ ≠ 0)
    (cr : ∀ n : ℕ, ContDiffAt ℝ n ρ 0) (hr : ρ 0 ≠ 0) :
    ∀ᶠ x in 𝓝 (a,(0:ℝ × ℝ)), let D := fderiv ℝ (fun y => J (x.1,y)) x.2
      (∫ u in 0..2*π, phaseSlope B Q ρ (u,0,x)) =
        ((ρ x.2)⁻¹ * (κ * D (0,1)), (ρ x.2)⁻¹ * -(κ * D (1,0))) := by
  let T := fun p : ℝ × ℝ × (ℝ × ℝ) => (p.1,(0:ℝ),p.2)
  let S := {p | ContDiffAt ℝ 1 (phaseSlope B Q ρ) (T p)}
  have sub : Icc 0 (2*π) ×ˢ {(a,(0:ℝ × ℝ))} ⊆ interior S := by
    rintro ⟨u,x⟩ ⟨hu,hx⟩
    change x = (a,0) at hx
    subst x
    have h : ContDiffAt ℝ 1 (phaseSlope B Q ρ) (u,0,a,0) := by
      simpa using phaseSlope_smooth cb cq cr hr u hu 1
    have c : Continuous T := by unfold T; fun_prop
    exact mem_interior_iff_mem_nhds.mpr
      ((c.tendsto (u,a,0)).eventually (h.eventually (by simp)))
  obtain ⟨U,V,_,ho,hU,hV,hS⟩ := generalized_tube_lemma isCompact_Icc isCompact_singleton
    isOpen_interior sub
  filter_upwards [ho.mem_nhds (hV (mem_singleton _)),phase_force cb cq act per hk] with x hx hf
  let F := fun u => phaseSlope B Q ρ (u,0,x)
  have c : ContinuousOn F (uIcc 0 (2*π)) := by
    rw [uIcc_of_le (by positivity : (0:ℝ) ≤ 2*π)]
    intro u hu
    have h : ContDiffAt ℝ 1 (phaseSlope B Q ρ) (u,0,x) :=
      interior_subset (hS (show (u,x) ∈ U ×ˢ V from ⟨hU hu,hx⟩))
    exact (h.continuousAt.comp (f := fun t => (t,0,x)) (by fun_prop)).continuousWithinAt
  let I := ∫ u in 0..2*π, F u
  let D := fderiv ℝ (fun y => J (x.1,y)) x.2
  have i : IntervalIntegrable F volume 0 (2*π) := c.intervalIntegrable
  have e₁ : I.1 = (ρ x.2)⁻¹ * (κ * D (0,1)) := by
    have eq := (ContinuousLinearMap.fst ℝ ℝ ℝ).intervalIntegral_comp_comm i
    change (∫ u in 0..2*π, (F u).1) = I.1 at eq
    rw [← eq]
    simp only [F,phaseSlope,zero_mul,add_zero,Prod.smul_fst,smul_eq_mul]
    rw [intervalIntegral.integral_const_mul,hf]
  have e₂ : I.2 = (ρ x.2)⁻¹ * -(κ * D (1,0)) := by
    have eq := (ContinuousLinearMap.snd ℝ ℝ ℝ).intervalIntegral_comp_comm i
    change (∫ u in 0..2*π, (F u).2) = I.2 at eq
    rw [← eq]
    simp only [F,phaseSlope,zero_mul,add_zero,Prod.smul_snd,smul_eq_mul]
    rw [intervalIntegral.integral_const_mul,intervalIntegral.integral_neg,hf]
  exact Prod.ext e₁ e₂

theorem phaseSlope_tangent {J : ℝ × (ℝ × ℝ) → ℝ} {κ : ℝ}
    (cb : ∀ u ∈ Icc 0 (2*π), ∀ n : ℕ, ContDiffAt ℝ n B (u,a,0))
    (cq : ∀ u ∈ Icc 0 (2*π), ∀ n : ℕ, ContDiffAt ℝ n Q (u,a,0))
    (act : ∀ᶠ x in 𝓝 (a,(0:ℝ × ℝ)), (∫ u in 0..2*π, B (u,x)) = κ * J x)
    (per : ∀ᶠ x in 𝓝 (a,(0:ℝ × ℝ)), Q (0,x) = Q (2*π,x)) (hk : κ ≠ 0)
    (cr : ∀ n : ℕ, ContDiffAt ℝ n ρ 0) (hr : ρ 0 ≠ 0) :
    ∀ᶠ x in 𝓝 (a,(0:ℝ × ℝ)), fderiv ℝ (fun y => J (x.1,y)) x.2
      (∫ u in 0..2*π, phaseSlope B Q ρ (u,0,x)) = 0 := by
  filter_upwards [phaseSlope_average cb cq act per hk cr hr] with x hx
  let D := fderiv ℝ (fun y => J (x.1,y)) x.2
  let I := ∫ u in 0..2*π, phaseSlope B Q ρ (u,0,x)
  have e₁ : I.1 = (ρ x.2)⁻¹ * (κ * D (0,1)) := congrArg Prod.fst hx
  have e₂ : I.2 = (ρ x.2)⁻¹ * -(κ * D (1,0)) := congrArg Prod.snd hx
  have e : I = I.1 • ((1,0) : ℝ × ℝ) + I.2 • ((0,1) : ℝ × ℝ) := by ext <;> simp
  change D I = 0
  rw [e,map_add,map_smul,map_smul,smul_eq_mul,smul_eq_mul,e₁,e₂]
  ring

end PlasmaLean.Circular
