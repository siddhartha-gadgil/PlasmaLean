/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphWallFiniteEvolutionHomologyOuterLaunchAffine

/-! # Reference balance for unrestricted smooth virtual velocities -/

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


theorem affine_div (d : ℝ × Space) (x : Space) :
    fieldDiv (Outer.Affine.change d) x = 3*d.1 := by
  rw [fieldDiv,affine_deriv,← trace_eq_div,map_smul,smul_eq_mul,TauCeti.traceCLM_apply]
  change d.1 * LinearMap.trace ℝ Space (LinearMap.id : Space →ₗ[ℝ] Space) = _
  simp [LinearMap.trace_id,Space,mul_comm]

include u

theorem station (c : ContDiff ℝ 1 X) :
    (∫ x in core v.R v.z, first X v.F (μ*(p-q)) x) +
    (∫ x in core v.S v.w \ core v.R v.z, first X v.G (μ*0) x) +
      sheet Ψ o (loadMap v.G rest.shell rest.shell (μ*q) 2 0) X = 0 := by
  obtain ⟨φ,b⟩ := Drift.exists_cut v.dom.co u.wall.op u.gap
  have k : ContDiff ℝ 1 (φ • X) := (b.smooth.of_le (by norm_num : (1:ℕ∞ω) ≤ ∞)).smul c
  have l : EqOn (φ • X) 0 Wᶜ := by
    intro x hx
    have g : φ x = 0 := by_contra fun n => hx (b.shell (subset_tsupport φ n))
    rw [Pi.smul_apply',g,zero_smul,Pi.zero_apply]
  have a : EqOn (φ • X) X (closure (core v.S v.w)) := by
    intro x hx
    rw [Pi.smul_apply',b.core hx,Pi.one_apply,one_smul]
  have h {D : Set Space} (e : D ⊆ core v.S v.w) (m : MeasurableSet D) (B : Space → Space)
      (r : ℝ) : (∫ x in D, first X B r x) = ∫ x in D, first (φ • X) B r x := by
    apply setIntegral_congr_fun m
    intro x hx
    have y := ((a.mono subset_closure).eventuallyEq_of_mem (v.dom.oo.mem_nhds (e hx))).fderiv_eq
      (𝕜:=ℝ)
    simp only [first,fieldDiv,y]
  have z : sheet Ψ o (loadMap v.G rest.shell rest.shell (μ*q) 2 0) X =
      sheet Ψ o (loadMap v.G rest.shell rest.shell (μ*q) 2 0) (φ • X) := by
    apply flux_eq u.reg
    intro x hx
    rw [u.last] at hx
    dsimp only
    rw [a (frontier_subset_closure ((Faces.last u).subset hx))]
  rw [h (subset_closure.trans v.nested) (inner_side v).md,h sdiff_subset (middle_side u).md,z]
  exact static (m:=rest) u rfl rfl k l 2

theorem launch_flux (d : ℝ × Space) :
    movedFlux Ψ o (Outer.Affine.change d) =
      -(volume.real (core v.S v.w) * (3*d.1)) := by
  have c : ContDiff ℝ 1 (Outer.Affine.change d) := (Outer.Affine.smooth d).of_le (by norm_num)
  have j := u.reg.gauss o u.ref.oo (u.ref.nest (subset_closure u.axis)) u.ref.dom.co c
  rw [u.outer] at j
  apply neg_injective
  rw [← j,neg_neg,← smul_eq_mul,← setIntegral_const]
  exact setIntegral_congr_fun v.dom.oo.measurableSet (fun _ _ => affine_div _ _)

end LaunchTest

end Outer

end Homology

end Evolution

end WallPath.Nonlinear
end Persist.GraphMetric
end PlasmaLean.Circular.Construction.Flow
