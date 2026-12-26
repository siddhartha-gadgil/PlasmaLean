/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingTracePressure

/-! # The physical incident field away from finite conductor tubes -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.CoilControl
open Set Filter Topology Fields MeasureTheory Vacuum Real
open scoped RealInnerProductSpace



theorem BoundedWinding.vacuum_decay {J : Space → Space} {μ : ℝ} (h : BoundedWinding μ J)
    {C : Set Space} (cc : IsCompact C) (off : ∀ x ∉ C, J x = 0) :
    VacuumField Cᶜ (volumeField μ J) ∧
    ∃ R M : ℝ, 0 < R ∧ {x : Space | R < ‖x‖} ⊆ Cᶜ ∧
      ∀ x : Space, R < ‖x‖ → ‖volumeField μ J x‖ ≤ M * ‖x‖ ^ (-3 : ℝ) := by
  let m := h.integrable.aestronglyMeasurable
  let j := C.indicator (m.mk J)
  have mj : Measurable j := m.measurable_mk.indicator cc.measurableSet
  have ej : J =ᵐ[volume] j := by
    filter_upwards [m.ae_eq_mk] with x hx
    by_cases hc : x ∈ C
    · simpa only [j,indicator_of_mem hc] using hx
    simp only [j,indicator_of_notMem hc,off x hc]
  have div : DivFreeCurrent volume j := by
    intro φ c _
    refine (integral_congr_ae ?_).trans (h.weak φ (c.of_le (by simp)))
    filter_upwards [ej] with x hx
    rw [hx,fderiv_apply_eq_inner']
  obtain ⟨vac,R,M,pR,far,dec⟩ := vacuumField_biotSavart_density mj
    (h.integrable.congr ej) cc (fun x hx => indicator_of_notMem hx _) div
  have e : volumeField μ J = μ • biotSavartMeasure volume j := by
    funext x
    simp only [volumeField,biotSavartMeasure,Pi.smul_apply,div_eq_mul_inv,smul_smul]
    congr 1
    apply integral_congr_ae
    filter_upwards [ej] with y hy
    rw [hy,currentKernel,inverseCube,← crossBilinear_apply,← crossBilinear_apply,map_smul]
  rw [e]
  refine ⟨vac.smul μ,R,‖μ‖*M,pR,far,fun x hx => ?_⟩
  rw [Pi.smul_apply,norm_smul,mul_assoc]
  exact mul_le_mul_of_nonneg_left (dec x hx) (norm_nonneg _)

theorem finite_vacuum {K : Set Space} {N : ℕ} {m : Fin N → Mount} {ρ μ : ℝ}
    (ok : ∀ i, LoopOK K (m i).line) (clear : ∀ i, (m i).Clear K ρ) (b : Fin N → ℝ) :
    let C := ⋃ i, (m i).tube ρ
    let J := totalCurrent m ρ b
    IsCompact C ∧ K ⊆ Cᶜ ∧ (∀ x ∉ C, J x = 0) ∧ VacuumField Cᶜ (volumeField μ J) ∧
    ∃ R M : ℝ, 0 < R ∧ {x : Space | R < ‖x‖} ⊆ Cᶜ ∧
      ∀ x : Space, R < ‖x‖ → ‖volumeField μ J x‖ ≤ M * ‖x‖ ^ (-3 : ℝ) := by
  intro C J
  have cp : IsCompact C := isCompact_iUnion fun i => (ok i).compact.cthickening
  have sub : K ⊆ Cᶜ := by
    rintro x hx hc
    obtain ⟨i,hi⟩ := mem_iUnion.mp hc
    exact disjoint_left.mp (clear i).2.2 hi hx
  have off (x) (hx : x ∉ C) : J x = 0 := by
    apply Finset.sum_eq_zero
    intro i _
    exact (m i).current_off _ fun h => hx (mem_iUnion.mpr ⟨i,(m i).conductor_sub ρ h⟩)
  exact ⟨cp,sub,off,(bounded_winding m clear μ b).vacuum_decay cp off⟩

def jetValue {K : Set Space} {n : ℕ} (z : Jet K n) (x : ↥K) : Space :=
  z 0 x 0

theorem jetValue_vacuum {K Ω : Set Space} {H : Space → Space}
    (v : VacuumField Ω H) (s : K ⊆ Ω) (n : ℕ) (x : ↥K) :
    jetValue (jet K n H) x = H x := by
  unfold jetValue
  rw [jet_apply (fun y hy => (v.analyticOnNhd y (s hy)).contDiffAt)]
  simp [iteratedFDeriv_zero_eq_comp]
  rfl

end PlasmaLean.Circular.CoilControl
