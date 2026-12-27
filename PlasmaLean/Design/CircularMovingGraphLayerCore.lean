/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularCoreCharts

/-! # A Lipschitz square covering the boundary of a toroidal core -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Flights
open Set Fields Forms Real PhaseData
open scoped NNReal

variable {R z : ℝ → ℝ → ℝ}

/-- Reducing both parameters modulo a full turn gives a single compact
parameter square for the entire torus. -/
theorem torus_square (h : PeriodicC2Torus R z) :
    ∃ K : ℝ≥0, LipschitzOnWith K (torusMap R z) (Icc 0 (2*π) ×ˢ Icc 0 (2*π)) ∧
      range (torusMap R z) = torusMap R z '' (Icc 0 (2*π) ×ˢ Icc 0 (2*π)) := by
  have cp : IsCompact (Icc 0 (2*π) ×ˢ Icc 0 (2*π)) := isCompact_Icc.prod isCompact_Icc
  obtain ⟨K,lip⟩ := LocallyLipschitzOn.exists_lipschitzOnWith_of_compact cp
    (h.contDiff_torusMap.of_le (by norm_num : (1 : WithTop ℕ∞) ≤ 2)).locallyLipschitz.locallyLipschitzOn
  refine ⟨K,lip,Subset.antisymm ?_ (image_subset_range _ _)⟩
  rintro _ ⟨q,rfl⟩
  obtain ⟨m,hm,_⟩ := existsUnique_sub_zsmul_mem_Ico two_pi_pos q.1 0
  obtain ⟨n,hn,_⟩ := existsUnique_sub_zsmul_mem_Ico two_pi_pos q.2 0
  rw [zero_add] at hm hn
  let p := (q.1 - m • (2*π), q.2 - n • (2*π))
  refine ⟨p,⟨Ico_subset_Icc_self hm,Ico_subset_Icc_self hn⟩,?_⟩
  have eq : p + (2*π*m,2*π*n) = q := by ext <;> simp [p,zsmul_eq_mul,mul_comm]
  have per := periodic_add_int h.periodicTorus.torusMap_add_θ h.periodicTorus.torusMap_add_φ p m n
  rw [eq] at per
  exact per.symm

/-- Neither the outward orientation nor an inverse parametrization is
required to cover the frontier of the chosen complementary component. -/
theorem core_square (h : EmbeddedTorus R z) :
    ∃ (a : ℝ) (K : ℝ≥0) (F : ℝ × ℝ → Space), 0 < a ∧
      LipschitzOnWith K F (Icc 0 a ×ˢ Icc 0 a) ∧
      frontier (core R z) ⊆ F '' (Icc 0 a ×ˢ Icc 0 a) := by
  obtain ⟨K,lip,eq⟩ := torus_square h.toPeriodicC2Torus
  refine ⟨2*π,K,torusMap R z,two_pi_pos,lip,?_⟩
  rw [← eq]
  exact component_frontier h.periodicTorus.isCompact_range_torusMap.isClosed _

end PlasmaLean.Circular.Construction.Flow.Persist.Flights
