/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingCompactEquilibrium

/-! # Energy convergence to a represented solution -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist
open Set Filter Topology
open scoped RealInnerProductSpace

variable {X : Type*} [AddCommGroup X] [Module ℝ X]

/-- For fixed n, send m to infinity in the Cauchy estimate. The final
diagonal term can be discarded by nonnegativity. -/
theorem energy_strong (A : X →ₗ[ℝ] X →ₗ[ℝ] ℝ)
    (symm : ∀ x z, A x z = A z x) (pos : ∀ x, 0 ≤ A x x)
    (u : ℕ → X) (z : X)
    (cauchy : Tendsto (fun p : ℕ × ℕ => A (u p.1 - u p.2) (u p.1 - u p.2)) atTop (𝓝 0))
    (weak : ∀ x, Tendsto (fun n => A x (u n)) atTop (𝓝 (A x z))) :
    Tendsto (fun n => A (u n - z) (u n - z)) atTop (𝓝 0) := by
  refine tendsto_order.mpr ⟨fun a ha => Eventually.of_forall (fun _ => ha.trans_le (pos _)),?_⟩
  intro ε pe
  obtain ⟨⟨N,M⟩,bound⟩ := eventually_atTop.mp (cauchy.eventually_le_const (half_pos pe))
  filter_upwards [eventually_ge_atTop N] with n hn
  let v := fun i => u i - z
  have limit : Tendsto (fun m => A (v n) (v m)) atTop (𝓝 0) := by
    simpa only [v,map_sub (A (u n - z)),sub_self] using
      (weak (v n)).sub_const (A (v n) z)
  have lim : Tendsto (fun m => A (v n) (v n) - 2 * A (v n) (v m)) atTop
      (𝓝 (A (v n) (v n))) := by
    simpa using (limit.const_mul 2).const_sub (A (v n) (v n))
  refine lt_of_le_of_lt (le_of_tendsto lim ?_) (half_lt_self pe)
  filter_upwards [eventually_ge_atTop M] with m hm
  have h : A (v n - v m) (v n - v m) ≤ ε/2 := by
    unfold v
    rw [sub_sub_sub_cancel_right]
    exact bound (n,m) ⟨hn,hm⟩
  simp only [map_sub,LinearMap.sub_apply,symm (v m) (v n)] at h
  linarith [pos (v m)]

theorem EnergyRegular.of_solution (A : X →ₗ[ℝ] X →ₗ[ℝ] ℝ)
    (symm : ∀ x z, A x z = A z x) (pos : ∀ x, x ≠ 0 → 0 < A x x) (z : X) :
    EnergyRegular A (fun x => A x z) := by
  have nn (x) : 0 ≤ A x x := by
    by_cases h : x = 0
    · simp [h]
    exact (pos x h).le
  exact fun u c w => ⟨z,energy_strong A symm nn u z c w⟩

end PlasmaLean.Circular.Construction.Flow.Persist
