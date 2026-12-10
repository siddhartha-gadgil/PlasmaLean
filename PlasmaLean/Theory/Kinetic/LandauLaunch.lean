/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import Mathlib.Analysis.Calculus.Deriv.Slope
public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Tactic

/-!
# Energy transfer at the launch of two Maxwellians of one physical species

The equal-mass Coulomb matrix is self-adjoint and annihilates relative velocity. These
properties reduce the integrands for tagged kinetic energy and the physical fourth moment.
The Maxwellian Gaussian averaging yielding the physical SI rate is in the companion note.
At the level of an evolution, a positive supplied initial right derivative rigorously
excludes any pulse whose cold-energy cap is exactly its initial value.
-/

public section
namespace PlasmaLean.Kinetic.LandauLaunch

open Set Filter
open scoped Topology

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Reduction of the cold energy integrand. `a,b` are the two inverse temperatures;
the positive mass and collision prefactors are outside this pairing. -/
theorem pair_energy (A : E →ₗ[ℝ] E) {v w : E} (hu : A (v - w) = 0) (a b : ℝ) :
    inner ℝ v (A (a • v - b • w)) = (a - b) * inner ℝ v (A v) := by
  have h : A v = A w := sub_eq_zero.mp (by simpa using hu)
  rw [map_sub, map_smul, map_smul, ← h, inner_sub_right, real_inner_smul_right,
    real_inner_smul_right]
  ring

/-- Adding both ordered pairs in the physical fourth moment leaves a scalar energy
difference. This reduction uses self-adjointness as well as the relative-velocity kernel. -/
theorem pair_fourth (A : E →ₗ[ℝ] E) (symm : ∀ x y, inner ℝ x (A y) = inner ℝ (A x) y)
    {v w : E} (hu : A (v - w) = 0) (a b : ℝ) :
    inner ℝ (‖v‖ ^ 2 • v - ‖w‖ ^ 2 • w) (A (a • v - b • w)) =
      (‖v‖ ^ 2 - ‖w‖ ^ 2) * (a - b) * inner ℝ v (A v) := by
  have h : A v = A w := sub_eq_zero.mp (by simpa using hu)
  have hpair : inner ℝ w (A v) = inner ℝ v (A v) := by rw [symm w, ← h, ← symm v]
  rw [map_sub, map_smul, map_smul, ← h, inner_sub_left, real_inner_smul_left,
    real_inner_smul_left, inner_sub_right, inner_sub_right]
  simp only [real_inner_smul_right, hpair]
  ring

/-- A positive derivative at launch from the right forces the cold energy above its
initial value within every positive pulse. No lower bound on the size of the excess
at a specified later time follows from this derivative alone. -/
theorem cold_budget_fails {K : ℝ → ℝ} {rate T : ℝ} (hT : 0 < T) (hr : 0 < rate)
    (hd : HasDerivWithinAt K rate (Ici 0) 0) : ∃ t ∈ Ioo 0 T, K 0 < K t := by
  have h := (hasDerivWithinAt_iff_tendsto_slope' (lt_irrefl (0 : ℝ))).mp hd.Ioi_of_Ici
  have hpos : ∀ᶠ t in 𝓝[>] (0 : ℝ), 0 < slope K 0 t := h.eventually (lt_mem_nhds hr)
  have htime : ∀ᶠ t in 𝓝[>] (0 : ℝ), t < T :=
    eventually_nhdsWithin_of_eventually_nhds (gt_mem_nhds hT)
  have hright : ∀ᶠ t in 𝓝[>] (0 : ℝ), 0 < t := self_mem_nhdsWithin
  obtain ⟨t, ⟨htp, hlt⟩, hs⟩ := ((hright.and htime).and hpos).exists
  refine ⟨t, ⟨htp, hlt⟩, ?_⟩
  rw [slope_def_field, sub_zero] at hs
  exact sub_pos.mp ((div_pos_iff_of_pos_right htp).mp hs)

end PlasmaLean.Kinetic.LandauLaunch
