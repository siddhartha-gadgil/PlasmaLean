/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphWallFiniteEvolutionHomologyOuterLaunchSignal

/-! # A quantitative pressure compatibility condition for affine normal launch -/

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

variable {i o : CurvedFace} {Ψ : Space ≃ₜ Space}
    {U J D K W : Set Space} {l μ p q b C : ℝ} {j : Jet K 0}
    {A M G F : Map3} {H : Space → Space}
    {v : TraceVacuum l j A M G F} (u : WallData v H μ p q b i o U J D W Ψ C)
variable {ρ σ γ t s : ℝ} {I : Set ℝ} {Y : Space → Space}

variable {m : Paths} {R : ℝ → Space ≃ₜ Space} {δ L r N : ℝ}
    {V X Z : Space → Space} {Ω : Set Space} {x : Space}

variable {φ : Space → ℝ} {f : ℝ → ℝ × Space}
variable {d : ℝ × Space}


def defect (B X : Space → Space) (d : ℝ × Space) (p γ : ℝ) (x : Space) :=
  -2*d.1*‖B x‖^2 - 3*d.1*p*γ - pressureRate B X (Outer.Affine.change d) p γ x

variable (pm : 0 ≤ μ) (pq : q ≤ p) (w : Solution v H W μ p q ρ σ γ m I)
    (hn : IsPreconnected I) (z : 0 ∈ I) (n : I.Nontrivial)
    (h : Normal Ψ o m.shell (Outer.Affine.change d)) (nd : d ≠ 0)
include u pm pq w hn z n h nd

/-- Only the normal trace of the initial velocity has been specified.
The velocity may have arbitrary tangential components, and the sheet
need not remain affine at any later instant. -/
theorem excess :
    cost Ψ o d + 9*d.1^2*(μ*q)*γ*volume.real (core v.S v.w) ≤
      ∫ y, defect v.G (Material.velocity m.shell 0) d (μ*q) γ (movedPoint Ψ o y) *
        areaRate Ψ o (Outer.Affine.change d) y ∂cellMeasure := by
  have e := necessary u pm pq w hn z n (Outer.Affine.smooth d) h
  have c : ContDiff ℝ 1 (Material.velocity m.shell 0) :=
    (smooth_velocity w.motion.shell).comp (contDiff_const.prodMk contDiff_id)
  rw [response_signal u c] at e
  have j := definite v.dom.outer u.reg u.last nd
  have f : Integrable (fun y =>
      signal v.G (Material.velocity m.shell 0) d (μ*q) γ (movedPoint Ψ o y) *
        areaRate Ψ o (Outer.Affine.change d) y) cellMeasure := by
    by_contra r
    exact (j.trans_le e).ne' (integral_undef r)
  have b : ContDiff ℝ 1 (Outer.Affine.change d) := (Outer.Affine.smooth d).of_le (by norm_num)
  have r := launch_flux u d
  rw [flux_rate u.reg] at r
  refine (add_le_add e (le_refl (9*d.1^2*(μ*q)*γ*volume.real (core v.S v.w)))).trans_eq ?_
  rw [show 9*d.1^2*(μ*q)*γ*volume.real (core v.S v.w) =
      -(3*d.1*(μ*q)*γ) * ∫ y, areaRate Ψ o (Outer.Affine.change d) y ∂cellMeasure by rw [r]; ring,
    ← integral_const_mul,← integral_add f ((area_int u b).const_mul _)]
  apply integral_congr_ae
  filter_upwards with y
  rw [signal,defect]
  ring

theorem defect_positive (p₀ : 0 ≤ q) :
    ∃ y, let x := Forms.torusMap v.S v.w y
         0 < defect v.G (Material.velocity m.shell 0) d (μ*q) γ x *
           ⟪Outer.Affine.change d x,movedNormal Ψ o y⟫ := by
  have g := zero_le_one.trans w.adiabatic.le
  have j : 0 < cost Ψ o d + 9*d.1^2*(μ*q)*γ*volume.real (core v.S v.w) :=
    add_pos_of_pos_of_nonneg (definite v.dom.outer u.reg u.last nd) (by positivity)
  have b := j.trans_le (excess u pm pq w hn z n h nd)
  by_contra i
  apply b.not_ge
  apply integral_nonpos
  intro y
  change defect _ _ _ _ _ _ * areaRate _ _ _ y ≤ 0
  by_contra! e
  apply i
  refine ⟨y,?_⟩
  rw [areaRate,u.last,mul_left_comm] at e
  exact pos_of_mul_pos_right e (u.reg.area_pos o y).le

end LaunchTest

end Outer

end Homology

end Evolution

end WallPath.Nonlinear
end Persist.GraphMetric
end PlasmaLean.Circular.Construction.Flow
