/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularRadialBand

/-! # A period-one parametrization of the mirror axis -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.PhaseData
open PolynomialField Vacuum Design.RationalStellarator Real Rotation
open Set Harmonic Axis Kinetic.GCLittlejohn Contract Fields

def bandAxis (s : ℝ) := circle (2*π*s)

theorem bandAxis_smooth : ContDiff ℝ 1 bandAxis := by
  unfold bandAxis circle
  fun_prop

theorem bandAxis_periodic : Function.Periodic bandAxis 1 := by
  intro s
  simp [bandAxis,circle,mul_add]

theorem bandAxis_range : Set.range bandAxis = mirrorAxis := by
  apply Set.Subset.antisymm
  · rintro _ ⟨s,rfl⟩
    obtain ⟨n,h,_⟩ := existsUnique_sub_zsmul_mem_Ico two_pi_pos (2*π*s) (-π)
    refine ⟨2*π*s-n • (2*π),⟨h.1,by linarith [h.2]⟩,?_⟩
    simp only [bandAxis,circle,zsmul_eq_mul,cos_sub_int_mul_two_pi,sin_sub_int_mul_two_pi]
  · rintro _ ⟨t,_,rfl⟩
    exact ⟨t/(2*π),by rw [bandAxis,mul_div_cancel₀ _ two_pi_pos.ne']⟩

end PlasmaLean.Circular.Construction.Flow.PhaseData
