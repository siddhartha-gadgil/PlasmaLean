/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphWallFiniteMaterialRegular

/-! # Local energy differentiation at fixed material position -/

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

namespace Material

variable {R : ℝ → Space ≃ₜ Space} {D : Set Space} {B : Space → Space}
    {t γ : ℝ}

private theorem rearrange {j : ℝ} (pj : 0 < j) (pg : 1 < γ)
    (m b d k μ p ρ : ℝ) :
    (2*m*j - b*d)/j^2 + 2*(μ*p)/(γ-1)*(d*(1-γ)*j^((1-γ)-1)) + μ*ρ*(2*k) =
      2*(m/j - b*d/(2*j^2) - μ*p*j^(-γ)*d + μ*ρ*k) := by
  rw [show (1:ℝ)-γ-1 = -γ by ring]
  have g := sub_pos.mpr pg
  field_simp
  ring

theorem rate_line (c : ContDiff ℝ 2 (fun z : ℝ × Space => R z.1 z.2))
    (t : ℝ) (x y : Space) :
    HasDerivAt (fun s => F R s x y) (Fdot R t x y) t := by
  simpa only [map_zero,add_zero] using (rate_F c t x).clm_apply (hasDerivAt_const t y)

/-- The magnetic, adiabatic and kinetic terms are differentiated along
one particle. No spatial derivative of the launch field is needed. -/
theorem rate_point (c : ContDiff ℝ 2 (fun z : ℝ × Space => R z.1 z.2))
    {x : Space} (j : 0 < J R t x) (pg : 1 < γ) (B : Space → Space) (μ p ρ : ℝ) :
    HasDerivAt (fun s => energyAt B R μ p ρ γ s x) (2*powerAt B R μ p ρ γ t x) t := by
  have dj := rate_J c t x
  have mag := (rate_line c t x (B x)).norm_sq.div dj j.ne'
  have heat := (dj.rpow_const (p := 1-γ) (Or.inl j.ne')).const_mul (2*(μ*p)/(γ-1))
  have kin := (rate_velocity c t x).norm_sq.const_mul (μ*ρ)
  have e := (mag.add heat).add kin
  rw [rearrange j pg] at e
  exact e

end Material

end WallPath.Nonlinear
end Persist.GraphMetric
end PlasmaLean.Circular.Construction.Flow
