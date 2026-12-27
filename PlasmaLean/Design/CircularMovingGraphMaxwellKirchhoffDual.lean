/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphMaxwellKirchhoffMode
public import PlasmaLean.Design.CircularMovingGraphMaxwellKirchhoffSphere
public import TauCeti.MeasureTheory.Constructions.HaarToSphere
public import TauCeti.Analysis.InnerProductSpace.LinearIsometry
public import Mathlib.Analysis.Fourier.LpSpace

/-! # The odd Maxwell propagator -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.MaxwellGroup
open Fields MeasureTheory Set Filter Topology NormedSpace FourierTransform
open scoped ComplexConjugate

open Metric Real
open scoped RealInnerProductSpace
namespace Kirchhoff

open Kernel
theorem nonzero_ae : ∀ᵐ ξ : Space, ξ ≠ 0 := by
  rw [ae_iff]
  simp
theorem pairing_shift (U W : State) (x : Space) :
    inner ℂ U (moved x W) = ∫ ξ, Kernel.phase x ξ * inner ℂ (fourier U ξ) (fourier W ξ) := by
  rw [← fourier.inner_map_map U,L2.inner_def]
  apply integral_congr_ae
  filter_upwards [moved_transform x W] with ξ e
  rw [e,inner_smul_right]

theorem pairing_sphere (U W : State) (t : ℝ) :
    ((t:ℂ)/(4*π)) * (∫ ω : Ray, inner ℂ U (moved (t • (ω:Space)) W) ∂sphereLaw) =
      ∫ ξ, (sine ξ t:ℂ) * inner ℂ (fourier U ξ) (fourier W ξ) := by
  let f := fun ξ => inner ℂ (fourier U ξ) (fourier W ξ)
  have i : Integrable f volume := L2.integrable_inner _ _
  have j : Integrable (fun p : Ray × Space =>
      Kernel.phase (t • (p.1:Space)) p.2 * f p.2) (sphereLaw.prod volume) := by
    have m : Continuous (fun p : Ray × Space => Kernel.phase (t • (p.1:Space)) p.2) := by
      simp only [Kernel.phase,Real.fourierChar_apply]
      fun_prop
    exact (i.comp_snd sphereLaw).mono (m.aestronglyMeasurable.mul (i.comp_snd sphereLaw).aestronglyMeasurable)
      (ae_of_all _ fun p => by simp [Kernel.phase])
  simp_rw [pairing_shift]
  rw [integral_integral_swap j,← integral_const_mul]
  apply integral_congr_ae
  filter_upwards [nonzero_ae] with ξ h
  rw [integral_mul_const,← mul_assoc,sphere_phase h]


theorem dual_odd (U : State) {V W : State} (d : Graph V W) (t : ℝ) :
    inner ℂ (free t U - free (-t) U) V =
      -2 * (((t:ℂ)/(4*π)) * ∫ ω : Ray,
        inner ℂ U (moved (t • (ω:Space)) W) ∂sphereLaw) := by
  rw [inner_sub_left,pairing,pairing,neg_neg,← inner_sub_right,
    ← fourier.inner_map_map U,map_sub,free_spec,free_spec,L2.inner_def,
    pairing_sphere,← integral_const_mul]
  apply integral_congr_ae
  filter_upwards [Lp.coeFn_sub (act (-t) (fourier V)) (act t (fourier V)),
    act_ae (-t) (fourier V),act_ae t (fourier V),d,nonzero_ae] with ξ h a b g p
  rw [h,Pi.sub_apply,a,b,g,← neg_sub,odd_mode p,inner_neg_right,inner_smul_right]
  ring

end Kirchhoff
end PlasmaLean.Circular.Construction.Flow.Persist.MaxwellGroup
