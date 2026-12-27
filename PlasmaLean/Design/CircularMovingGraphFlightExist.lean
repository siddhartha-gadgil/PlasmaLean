/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingDoubleExtension
public import PlasmaLean.Theory.Kinetic.LorentzExistence

/-! # Full Lorentz trajectories on a protected part of a vacuum field -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist

open Fields Fields.ODEGlobal Vacuum Kinetic Set

variable {K W : Set Space} {B : Space → Space} {L k : ℝ}

/-- The extension is used outside K only. Its magnetic force remains
perpendicular to the velocity at every time. -/
private theorem extension_flight {G : Space → Space} (c : ContDiff ℝ 1 G)
    (eq : EqOn G B K) (a : ℝ) (x₀ v₀ : Space) :
    ∃ x v : ℝ → Space, x 0 = x₀ ∧ v 0 = v₀ ∧ (∀ t, ‖v t‖ = ‖v₀‖) ∧
    (∀ t, HasDerivAt x (v t) t) ∧
    ∀ t, x t ∈ K → HasDerivAt v (a • cross (v t) (B (x t))) t := by
  have hf : ContDiffOn ℝ 1 (lorentzField 1 a G) univ := by
    simpa using lorentzField_contDiffOn 1 a (V := univ) c.contDiffOn
  obtain ⟨γ,h₀,hγ⟩ := exists_global_of_apriori isOpen_univ hf (mem_univ (x₀,v₀))
    (lorentz_apriori_univ 1 a G x₀ v₀)
  refine ⟨fun t => (γ t).1,fun t => (γ t).2,congrArg Prod.fst h₀,congrArg Prod.snd h₀,?_,?_,?_⟩
  · intro t
    have h := speed_eq_Icc (γ := γ) (a := min 0 t) (b := max 0 t)
      (fun u _ => hγ u) (show t ∈ Icc _ _ from ⟨min_le_right _ _,le_max_right _ _⟩)
      (show (0 : ℝ) ∈ Icc _ _ from ⟨min_le_left _ _,le_max_left _ _⟩)
    rwa [h₀] at h
  · exact fun t => (hγ t).fst
  · intro t ht
    obtain ⟨w,dw,e⟩ := (lorentzOrbit_of_flow one_ne_zero hγ).newton t
    simp only [one_smul,zero_add,eq ht] at e
    exact e ▸ dw

/-- A compact protected region is chosen before the charge-to-mass
ratio, starting point and velocity. -/
theorem flight_exists (vac : VacuumField W B) (cp : IsCompact K) (sub : K ⊆ W)
    (a : ℝ) (x₀ v₀ : Space) :
    ∃ x v : ℝ → Space, x 0 = x₀ ∧ v 0 = v₀ ∧ (∀ t, ‖v t‖ = ‖v₀‖) ∧
    (∀ t, HasDerivAt x (v t) t) ∧
    ∀ t, x t ∈ K → HasDerivAt v (a • cross (v t) (B (x t))) t := by
  obtain ⟨G,c,_,eq⟩ := CurvedFace.cut_regular cp vac.isOpen sub le_rfl vac.contDiffOn
  exact extension_flight (c.of_le (by norm_num)) (fun x hx => (eq x hx).self_of_nhds) a x₀ v₀

/-- Stretch the spatial field without altering the species or birth velocity. -/
theorem flight_exists_dilate (vac : VacuumField W B) (cp : IsCompact K) (sub : K ⊆ W)
    (pl : 0 < L) (a : ℝ) (x₀ v₀ : Space) :
    ∃ x v : ℝ → Space, x 0 = x₀ ∧ v 0 = v₀ ∧ (∀ t, ‖v t‖ = ‖v₀‖) ∧
    (∀ t, HasDerivAt x (v t) t) ∧
    ∀ t, x t ∈ (fun y => L • y) '' K →
      HasDerivAt v (a • cross (v t) (B (L⁻¹ • x t))) t := by
  obtain ⟨G,c,_,eq⟩ := CurvedFace.cut_regular cp vac.isOpen sub le_rfl vac.contDiffOn
  apply extension_flight (B := fun x => B (L⁻¹ • x)) (G := fun x => G (L⁻¹ • x))
    ((c.of_le (by norm_num : (1 : WithTop ℕ∞) ≤ 2)).comp (by fun_prop))
  rintro _ ⟨y,hy,rfl⟩
  simp only [inv_smul_smul₀ pl.ne']
  exact (eq y hy).self_of_nhds

/-- One spatial Lipschitz constant on the entire compact set, including
pairs of points in distinct components. -/
theorem flight_lipschitz (vac : VacuumField W B) (cp : IsCompact K) (sub : K ⊆ W) :
    ∃ k : ℝ, 0 < k ∧ ∀ x ∈ K, ∀ y ∈ K, ‖B x - B y‖ ≤ k * ‖x-y‖ := by
  obtain ⟨G,c,_,eq⟩ := CurvedFace.cut_regular cp vac.isOpen sub le_rfl vac.contDiffOn
  obtain ⟨r,h⟩ := LocallyLipschitzOn.exists_lipschitzOnWith_of_compact cp
    (c.of_le (by norm_num : (1 : WithTop ℕ∞) ≤ 2)).locallyLipschitz.locallyLipschitzOn
  refine ⟨r+1,by positivity,?_⟩
  intro x hx y hy
  rw [← (eq x hx).self_of_nhds,← (eq y hy).self_of_nhds,← dist_eq_norm,← dist_eq_norm]
  exact (h.dist_le_mul _ hx _ hy).trans
    (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) dist_nonneg)

/-- Dilation divides the physical Lipschitz constant by the length factor. -/
theorem flight_lipschitz_dilate (pl : 0 < L)
    (lip : ∀ x ∈ K, ∀ y ∈ K, ‖B x - B y‖ ≤ k * ‖x-y‖) :
    ∀ x ∈ (fun z => L • z) '' K, ∀ y ∈ (fun z => L • z) '' K,
      ‖B (L⁻¹ • x) - B (L⁻¹ • y)‖ ≤ (k/L) * ‖x-y‖ := by
  rintro _ ⟨x,hx,rfl⟩ _ ⟨y,hy,rfl⟩
  rw [inv_smul_smul₀ pl.ne',inv_smul_smul₀ pl.ne',← smul_sub,norm_smul,Real.norm_eq_abs,
    abs_of_pos pl,← mul_assoc,div_mul_cancel₀ _ pl.ne']
  exact lip x hx y hy

end PlasmaLean.Circular.Construction.Flow.Persist
