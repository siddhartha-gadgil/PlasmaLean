/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphWallFiniteHodge

/-! # Weak divergence and transported normal data in the vacuum -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow
open Set Filter Topology Fields MeasureTheory Real
open PolynomialField Vacuum Design.RationalStellarator Real Rotation
open Harmonic Axis Control Forms Contract CircleEquation
open PlasmaLean.Circular.CoilControl.Newton

namespace Persist
open Metric

open PhaseData
open CoilControl CoilControl.SmoothBoundary
open Fields.QSRank
open scoped RealInnerProductSpace
namespace GraphMetric

open CurvedFace Frequency
open scoped ContDiff

namespace WallPath
namespace Nonlinear

open WallVacuum

variable {D W : Set Space} {B X Y V : Space → Space} {Φ : Space ≃ₜ Space}

theorem div_zero (s : Side D B) {ψ : Space → ℝ} (c : ContDiff ℝ 1 ψ)
    (u : tsupport ψ ⊆ D) :
    (∫ x in D, fderiv ℝ ψ x (B x)) = 0 := by
  obtain ⟨Ω,t,l,cb⟩ := s.ext
  obtain ⟨F,a,k,e⟩ := cut_regular s.cp t l (by norm_num) cb
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero (fun x hx => by
    simp [fderiv_of_notMem_tsupport ℝ (show x ∉ tsupport ψ from mt (@u x) hx)])]
  refine Eq.trans ?_ (integral_fieldDiv_eq_zero (c.smul a) k.smul_left)
  apply integral_congr_ae
  filter_upwards with x
  change _ = fieldDiv (fun y => ψ y • F y) x
  rw [fieldDiv_smul (c.differentiable one_ne_zero x) (a.differentiable one_ne_zero x),
    QSRank.along]
  by_cases h : x ∈ tsupport ψ
  · have hx := u h
    have eq := e x (subset_closure hx)
    have z : fieldDiv F x = 0 := by
      rw [fieldDiv,eq.fderiv_eq]
      exact s.div x hx
    rw [eq.self_of_nhds,z,mul_zero,add_zero]
  simp [image_eq_zero_of_notMem_tsupport h,fderiv_of_notMem_tsupport ℝ h]

/-- For a test reaching the wall this identity retains the prescribed
wall flux, which need not be zero. -/
theorem Allowed.normal (h : Allowed D Φ B Y) (s : Side D B) (w : Chart W V Φ)
    {ψ : Space → ℝ} (c : ContDiff ℝ 2 ψ) :
    (∫ x in Φ '' D, fderiv ℝ ψ x (Y x)) = ∫ x in D, fderiv ℝ (ψ ∘ Φ) x (B x) := by
  obtain ⟨cg,z⟩ := gradient_test c
  have eq := h.2 (gradient ψ) ⟨univ,isOpen_univ,subset_univ _,cg.contDiffOn,fun x _ => z x⟩
  dsimp only at eq
  rw [push_pair s.md (w.smooth.of_le (by norm_num)) (w.backward.of_le (by norm_num))] at eq
  simp_rw [ContinuousLinearMap.adjoint_inner_right,real_inner_comm (gradient ψ _) _,inner_gradient_left] at eq
  rw [eq]
  apply setIntegral_congr_fun s.md
  intro x _
  dsimp only
  rw [fderiv_comp x (c.differentiable (by norm_num) _) (w.smooth.differentiable (by norm_num) x)]
  rfl

theorem Allowed.div (h : Allowed D Φ B Y) (s : Side D B) (w : Chart W V Φ)
    {ψ : Space → ℝ} (c : ContDiff ℝ 2 ψ) (u : tsupport ψ ⊆ Φ '' D) :
    (∫ x in Φ '' D, fderiv ℝ ψ x (Y x)) = 0 := by
  rw [h.normal s w c]
  apply div_zero s ((c.comp w.smooth).of_le (by norm_num))
  intro x hx
  exact Φ.injective.mem_set_image.mp (u (tsupport_comp_subset_preimage ψ Φ.continuous hx))

end Nonlinear
end WallPath
end GraphMetric
end Persist
end PlasmaLean.Circular.Construction.Flow
