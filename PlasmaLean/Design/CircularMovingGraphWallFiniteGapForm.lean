/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphWallFiniteGapEnvelope
public import PlasmaLean.Design.CircularMovingGraphWallFiniteMaterialRegular

/-! # Bilinear energy of fixed fluxes in the moving domain -/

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

namespace Gap

open Material WallVacuum

variable {D W : Set Space} {B Y V X Z : Space → Space}
    {R : ℝ → Space ≃ₜ Space} {t s : ℝ} {x : Space} {I : Set ℝ}

variable {a b : Space} {L r m : ℝ}

def form (R : ℝ → Space ≃ₜ Space) (t : ℝ) (x a b : Space) :=
  ⟪F R t x a,F R t x b⟫ / J R t x

def rate (R : ℝ → Space ≃ₜ Space) (t : ℝ) (x a b : Space) :=
  ((⟪F R t x a,Fdot R t x b⟫ + ⟪Fdot R t x a,F R t x b⟫) * J R t x -
    ⟪F R t x a,F R t x b⟫ * Jdot R t x) / J R t x ^ 2

theorem derivative (c : ContDiff ℝ 2 (fun z : ℝ × Space => R z.1 z.2))
    (h : 0 < J R t x) (a b : Space) :
    HasDerivAt (fun s => form R s x a b) (rate R t x a b) t := by
  have v (a : Space) : HasDerivAt (fun s => F R s x a) (Fdot R t x a) t := by
    simpa using (rate_F c t x).clm_apply (hasDerivAt_const t a)
  exact ((v a).inner ℝ (v b)).div (rate_J c t x) h.ne'

theorem form_diag (R : ℝ → Space ≃ₜ Space) (t : ℝ) (x a : Space) :
    form R t x a a = ‖F R t x a‖^2 / J R t x := by rw [form,real_inner_self_eq_norm_sq]

theorem rate_diag (p : 0 < J R t x) (B : Space → Space) :
    rate R t x (B x) (B x) = 2 * powerAt B R 0 0 0 0 t x := by
  rw [rate,real_inner_comm (F R t x (B x)) (Fdot R t x (B x)),real_inner_self_eq_norm_sq]
  simp only [powerAt,zero_mul,sub_zero,add_zero]
  field_simp
  ring

theorem form_scale (R : ℝ → Space ≃ₜ Space) (t : ℝ) (x a b : Space) (r s : ℝ) :
    form R t x (r • a) (s • b) = r*s*form R t x a b := by
  simp only [form,map_smul,real_inner_smul_left,real_inner_smul_right]
  ring

theorem rate_scale (R : ℝ → Space ≃ₜ Space) (t : ℝ) (x a b : Space) (r s : ℝ) :
    rate R t x (r • a) (s • b) = r*s*rate R t x a b := by
  simp only [rate,map_smul,real_inner_smul_left,real_inner_smul_right]
  ring

theorem expand (R : ℝ → Space ≃ₜ Space) (t : ℝ) (x a b : Space) :
    form R t x b b = form R t x a a + 2*form R t x a (b-a) + form R t x (b-a) (b-a) := by
  simp only [form,map_sub,inner_sub_left,inner_sub_right]
  rw [real_inner_comm (F R t x a) (F R t x b)]
  ring

end Gap
end Nonlinear
end WallPath
end GraphMetric
end Persist
end PlasmaLean.Circular.Construction.Flow
