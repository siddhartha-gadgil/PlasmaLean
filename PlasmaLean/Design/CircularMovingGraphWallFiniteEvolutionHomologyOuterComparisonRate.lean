/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphWallFiniteEvolutionHomologyOuterHeatRate

/-! # Shape derivative in terms of the physical vacuum and the reference load -/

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

namespace Affine

variable {i o : CurvedFace} {Ψ : Space ≃ₜ Space}
    {U J D K W : Set Space} {l μ p q b C : ℝ} {j : Jet K 0}
    {A M G F : Map3} {H : Space → Space}
    {v : TraceVacuum l j A M G F} (u : WallData v H μ p q b i o U J D W Ψ C)
variable {ρ σ γ t s : ℝ} {I : Set ℝ} {Y : Space → Space}

variable {m : Paths} {R : ℝ → Space ≃ₜ Space} {δ L r N : ℝ}
    {V X Z : Space → Space} {Ω : Set Space} {x : Space}

variable {φ : Space → ℝ} {f : ℝ → ℝ × Space}
variable {d : ℝ × Space}


namespace Comparison

variable (a : Comparison (core v.S v.w) W R φ f N)
include a

theorem motion : MotionOn v W (Drift.paths R) univ := by
  have l (t) (x : Space) : 0 < Material.J R t x := by
    rw [Material.J,Material.F,(a.charts t).jac]
    exact (a.charts t).pos x
  refine ⟨a.regular,a.regular,a.regular,fun t _ x _ => l t x,fun t _ x _ => l t x,
    ?_,fun _ _ => rfl,fun _ _ => rfl⟩
  intro s _
  have e : displacement R s = lift φ (f s) := by
    funext x
    change R s x - x = _
    rw [(a.charts s).chart,add_sub_cancel_left]
  change Chart W (displacement R s) (R s)
  rw [e]
  exact a.charts s

include u

theorem material_flux (t : ℝ) :
    movedFlux Ψ o (Material.velocity R t) = -(volume.real (core v.S v.w) * (3 * speed f t)) := by
  have j := u.reg.gauss o u.ref.oo (u.ref.nest (subset_closure u.axis))
    u.ref.dom.co (a.material t)
  rw [u.outer] at j
  apply neg_injective
  rw [← j,neg_neg,← smul_eq_mul,← setIntegral_const]
  exact setIntegral_congr_fun v.dom.oo.measurableSet (fun _ hx => a.velocity_div v.dom.oo t hx)

theorem derivative (g : Gap.Static (W \ core v.S v.w) (H+v.correction.Y) (R t) Y)
    (pg : 1 < γ) :
    HasDerivAt (potential v H W μ p q γ R f)
      (2 * (effort (W \ core v.S v.w) R t Y -
        (1+(f t).1)⁻¹ ^ 2 * power Ψ o v.G rest.shell t 1 (μ*q) γ (Material.velocity R t) +
        μ*q * Jump.defect (1+(f t).1) γ * movedFlux Ψ o (Material.velocity R t))) t := by
  have d := (energy_rate u (a.motion (v:=v)) (mem_univ t) g
    (by norm_num : (1:ℝ) < 4/3) 0 0).hasDerivAt univ_mem
  simp only [Drift.paths] at d
  rw [a.work v.dom.oo (subset_closure.trans v.nested) (inner_side v).md,
    a.work v.dom.oo sdiff_subset (middle_side u).md,← mul_add,← mul_add,← mul_add,
    reference u (a.material t) (a.material_wall t) γ t] at d
  have b := (((correction_rate (a.scale t) pg (μ*q)).comp t
    (a.speed_rate t)).const_mul (volume.real (core v.S v.w)))
  convert d.add b using 1
  · ext1 s
    simp only [potential,correction,Function.comp_apply,Pi.add_apply,Drift.paths]
    ring
  rw [a.material_flux u]
  unfold effort
  ring

end Comparison

end Affine

end Outer

end Homology

end Evolution

end WallPath.Nonlinear
end Persist.GraphMetric
end PlasmaLean.Circular.Construction.Flow
