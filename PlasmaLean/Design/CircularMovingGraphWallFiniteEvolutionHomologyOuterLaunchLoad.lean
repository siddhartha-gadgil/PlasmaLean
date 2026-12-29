/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphWallFiniteEvolutionHomologyOuterLaunchReadout

/-! # Eliminating the moving chart from the pulled pressure slope -/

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

def loadRate (B U V : Space → Space) (p γ : ℝ) (x : Space) : Matrix :=
  (-(‖B x‖^2 / 2)) • (-fderiv ℝ V x) +
    (fieldDiv V x * (-(‖B x‖^2 / 2)) - pressureRate B U V p γ x) • ContinuousLinearMap.id ℝ Space

theorem load_rate (a : Regular Q) (c : Regular R)
    (l : Q 0 = Homeomorph.refl _) (z : R 0 = Homeomorph.refl _)
    (k : ContDiffAt ℝ 1 B x) (p γ : ℝ) :
    secant (loadMap B Q R p γ) 0 x =
      loadRate B (Material.velocity Q 0) (Material.velocity R 0) p γ x := by
  have d := ((rate_J c 0 x).mul ((readout_rate a c l z k p γ).const_sub p)).smul
    (inverse_rate c z x)
  simp only [Pi.mul_apply,first_J z,first_readout l z,first_F z,initial_Jdot c z,one_mul,
    show p - (‖B x‖^2 / 2 + p) = -(‖B x‖^2 / 2) by ring,← sub_eq_add_neg] at d
  rw [secant,dslope_same,loadRate]
  rw [show (ContinuousLinearMap.id ℝ Space).inverse = ContinuousLinearMap.id ℝ Space by simp] at d
  exact d.deriv

theorem Extension.gradient {V : Space → Space} (a : Extension E W Q V R)
    (o : IsOpen E) (k : ContDiff ℝ 1 V) :
    EqOn (fderiv ℝ (Material.velocity R 0)) (fderiv ℝ V) (closure E) := by
  have e : EqOn (Material.velocity R 0) V E := a.initial.mono subset_closure
  have l : EqOn (fderiv ℝ (Material.velocity R 0)) (fderiv ℝ V) E :=
    fun _ hx => (e.eventuallyEq_of_mem (o.mem_nhds hx)).fderiv_eq
  have c : ContDiff ℝ 1 (Material.velocity R 0) :=
    (smooth_velocity a.regular).comp (contDiff_const.prodMk contDiff_id)
  exact l.closure (c.continuous_fderiv one_ne_zero) (k.continuous_fderiv one_ne_zero)

theorem Extension.load {V : Space → Space} (a : Extension E W Q V R)
    (o : IsOpen E) (k : ContDiff ℝ 1 V) (q : Regular Q) (l : Q 0 = Homeomorph.refl _)
    (b : ContDiffAt ℝ 1 B x) (h : x ∈ closure E) (p γ : ℝ) :
    secant (loadMap B Q R p γ) 0 x = loadRate B (Material.velocity Q 0) V p γ x := by
  rw [load_rate q a.regular l a.base b]
  simp only [loadRate,pressureRate,fieldDiv,a.initial h,a.gradient o k h]

end LaunchTest

end Outer

end Homology

end Evolution

end WallPath.Nonlinear
end Persist.GraphMetric
end PlasmaLean.Circular.Construction.Flow
