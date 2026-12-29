/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphWallFiniteEvolutionHomologyOuterLaunchDrift

/-! # The measured pressure rate depends only on initial velocity and its gradient -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow
open Set Filter Topology Fields MeasureTheory Real
open scoped Interval
open PolynomialField Vacuum Design.RationalStellarator Real Rotation
open Harmonic Axis Control Forms Contract CircleEquation
open PlasmaLean.Circular.CoilControl.Newton

namespace Persist.GraphMetric
open Metric PhaseData CoilControl CoilControl.SmoothBoundary
open Fields.QSRank
open scoped RealInnerProductSpace ContDiff
open CurvedFace Frequency
namespace WallPath.Nonlinear

namespace Evolution

open Material WallVacuum

namespace Homology

open Hyperbolic Interior

namespace Outer

namespace LaunchTest

open Outer.Affine Outer.Slip

variable {R : ℝ → Space ≃ₜ Space} {D E W : Set Space}
    {s t r δ L M μ p q γ : ℝ} {V X B : Space → Space} {x : Space}

variable {φ : Space → ℝ} {f : ℝ → ℝ × Space}
variable {d : ℝ × Space}


variable {Q : ℝ → Space ≃ₜ Space}

def pressureRate (B U V : Space → Space) (p γ : ℝ) (x : Space) :=
  ⟪B x,fderiv ℝ U x (B x) + fderiv ℝ B x (V x - U x)⟫ -
    (‖B x‖^2 + p*γ) * fieldDiv U x

theorem along_label (a : Regular Q) (c : Regular R)
    (l : Q 0 = Homeomorph.refl _) (z : R 0 = Homeomorph.refl _) (x : Space) :
    HasDerivAt (fun t => Material.F Q t (label Q R t x)) (fderiv ℝ (Material.velocity Q 0) x) 0 ∧
    HasDerivAt (fun t => Material.J Q t (label Q R t x)) (fieldDiv (Material.velocity Q 0) x) 0 := by
  have b := label_rate a c l z x
  constructor
  · apply drift_rate (smooth_F a) (first_F l) b
    rw [zero_label l z,← Fdot_eq a]
    exact rate_F a _ _
  apply drift_rate (smooth_J a) (first_J l) b
  rw [zero_label l z,← initial_Jdot a l]
  exact rate_J a _ _

theorem readout_rate (a : Regular Q) (c : Regular R)
    (l : Q 0 = Homeomorph.refl _) (z : R 0 = Homeomorph.refl _)
    (k : ContDiffAt ℝ 1 B x) (p γ : ℝ) :
    HasDerivAt (fun t => readout B Q R p γ t x)
      (pressureRate B (Material.velocity Q 0) (Material.velocity R 0) p γ x) 0 := by
  obtain ⟨f,j⟩ := along_label a c l z x
  have b : DifferentiableAt ℝ B (label Q R 0 x) := by
    rw [zero_label l z]; exact k.differentiableAt one_ne_zero
  have r := b.hasFDerivAt.comp_hasDerivAt 0 (label_rate a c l z x)
  have d : 0 < Material.J Q 0 (label Q R 0 x) := by rw [first_J l]; exact zero_lt_one
  have e := j.fun_inv d.ne'
  have g := ((e.smul (f.clm_apply r)).norm_sq.div_const (2:ℝ)).fun_add
    ((e.rpow_const (p:=γ) (.inl (inv_ne_zero d.ne'))).const_mul p)
  have h := j.continuousAt.eventually (lt_mem_nhds d)
  apply HasDerivAt.congr_of_eventuallyEq _ (h.mono fun t ht => readout_pull ht B p γ)
  convert g using 1
  · rfl
  simp only [Pi.smul_apply',Function.comp_apply,zero_label l z,first_F l,first_J l,inv_one,
    one_pow,div_one,one_rpow,ContinuousLinearMap.id_apply,one_smul,inner_add_right,
    real_inner_smul_right,real_inner_self_eq_norm_sq,pressureRate]
  ring

end LaunchTest

end Outer

end Homology

end Evolution

end WallPath.Nonlinear
end Persist.GraphMetric
end PlasmaLean.Circular.Construction.Flow
