/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphCoilWeak
public import PlasmaLean.Design.CircularMovingGraphScaledWave

/-! # Weak waves on pulses proportional to device size -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric.Active

open Set
open scoped RealInnerProductSpace


variable {X Y : Type} [AddCommGroup X] [Module ℝ X]
  [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y]
  {J : X →ₗ[ℝ] Y} {Q : QuadraticForm ℝ X} {c : ℝ} (s : ShiftCompletion J Q c)



def Pulse : Prop :=
  ∀ L : ℝ, 0 < L → ∀ (x : Domain s.j) (y : Target s.j), ∃ u v,
    EnergyWave.ScaledSolution (embed s.j) c L x y u v ∧
    (∀ t : ℝ, 0 ≤ t → L^3*‖v t‖^2 + L*potential s (u t) =
      L^3*‖y‖^2 + L*potential s x) ∧
    (∀ τ t : ℝ, t ∈ Icc 0 (L*τ) → ‖u t‖^2 + L^2*‖v t‖^2 ≤
      Real.exp (2*|c| * τ)*(‖x‖^2 + L^2*‖y‖^2)) ∧
    ∀ f g, EnergyWave.ScaledSolution (embed s.j) c L x y f g →
      EqOn u f (Ici 0) ∧ EqOn v g (Ici 0)

theorem pulse (d : Dynamics s) : Pulse s := by
  intro L pl x y
  obtain ⟨u,v,sol,energy,growth,_⟩ := d x (L • y)
  have sol' := sol.scale pl
  rw [inv_smul_smul₀ pl.ne'] at sol'
  have scale (z : Target s.j) : L^2 * ‖L⁻¹ • z‖^2 = ‖z‖^2 := by
    rw [norm_smul,Real.norm_of_nonneg (inv_pos.mpr pl).le]
    field_simp
  refine ⟨_,_,sol',?_,?_,fun _ _ h => sol'.unique h pl (injective s.j) (dense s.j)⟩
  · intro t ht
    have h := energy (t/L) (div_nonneg ht pl.le)
    rw [norm_smul,Real.norm_of_nonneg pl.le,mul_pow] at h
    unfold potential
    linarith only [congrArg (L * ·) h,congrArg (L * ·) (scale (v (t/L)))]
  · intro τ t ht
    have h := growth (t/L) (div_nonneg ht.1 pl.le)
    rw [norm_smul,Real.norm_of_nonneg pl.le,mul_pow] at h
    rw [scale]
    exact h.trans (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr
      (mul_le_mul_of_nonneg_left ((div_le_iff₀ pl).mpr
        (ht.2.trans_eq (mul_comm _ _))) (by positivity))) (by positivity))

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric.Active
