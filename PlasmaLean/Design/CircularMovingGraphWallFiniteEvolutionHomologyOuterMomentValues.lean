/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphWallFiniteEvolutionHomologyOuterMomentSmooth

/-! # Volume and first moments of an observed affine shape -/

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

namespace Slip

open Outer.Affine

variable {i o : CurvedFace} {Ψ : Space ≃ₜ Space}
    {U J D K W : Set Space} {l μ p q b C : ℝ} {j : Jet K 0}
    {A M G F : Map3} {H : Space → Space}
    {v : TraceVacuum l j A M G F} (u : WallData v H μ p q b i o U J D W Ψ C)
variable {ρ σ γ t s : ℝ} {I : Set ℝ} {Y : Space → Space}

variable {m : Paths} {R : ℝ → Space ≃ₜ Space} {δ L r N : ℝ}
    {V X Z : Space → Space} {Ω : Set Space} {x : Space}

variable {φ : Space → ℝ} {f : ℝ → ℝ × Space}
variable {d : ℝ × Space}


theorem moved_moment (a : Regular R) (p : Oriented R t D) (md : MeasurableSet D)
    (h : R t '' D = move d '' D) (r : 0 < 1+d.1) (φ : Space → ℝ) :
    moment D R φ t = (1+d.1)^3 * ∫ x in D, φ (move d x) := by
  let Q : Space ≃ₜ Space := (Homeomorph.smulOfNeZero _ r.ne').trans (Homeomorph.addRight d.2)
  have i : InjOn (move d) D := Q.injective.injOn
  have k (x : Space) (_ : x ∈ D) :=
    (move_derivative d x).hasFDerivWithinAt (s := D)
  have j : ((1+d.1) • ContinuousLinearMap.id ℝ Space).det = (1+d.1)^3 := by
    change LinearMap.det ((1+d.1) • (LinearMap.id : Space →ₗ[ℝ] Space)) = _
    rw [LinearMap.det_smul,LinearMap.det_id,mul_one]
    simp [Space]
  rw [moment_eq md a p,h,integral_image_eq_integral_abs_det_fderiv_smul volume md k i,
    ← integral_const_mul]
  simp only [j,abs_of_pos (pow_pos r 3),smul_eq_mul]

theorem moved_coordinate (a : Regular R) (p : Oriented R t D)
    (md : MeasurableSet D) (kd : IsCompact (closure D))
    (h : R t '' D = move d '' D) (r : 0 < 1+d.1) (k : Fin 3) :
    moment D R (EuclideanSpace.proj k) t =
      (1+d.1)^3 * ((1+d.1) * (∫ x in D, EuclideanSpace.proj k x) + volume.real D * d.2 k) := by
  have l : IntegrableOn (EuclideanSpace.proj k : Space → ℝ) D :=
    ((EuclideanSpace.proj k).continuous.continuousOn.integrableOn_compact kd).mono_set subset_closure
  have e : IntegrableOn (fun _ : Space => d.2 k) D :=
    integrableOn_const (measure_mono subset_closure |>.trans_lt kd.measure_lt_top).ne
  rw [moved_moment a p md h r]
  change (1+d.1)^3 * (∫ x in D, (1+d.1) * EuclideanSpace.proj k x + d.2 k) = _
  rw [integral_add (l.const_mul _) e,integral_const_mul,setIntegral_const,smul_eq_mul]

include u

theorem enclosed_pos : 0 < volume.real (core v.S v.w) :=
  (volume_pos u).trans_le (measureReal_mono (subset_closure.trans v.nested)
    ((measure_mono subset_closure).trans_lt v.dom.co.measure_lt_top).ne)

theorem moved_volume (a : Regular R) (p : Oriented R t (core v.S v.w))
    (h : R t '' core v.S v.w = move d '' core v.S v.w) (r : 0 < 1+d.1) :
    moment (core v.S v.w) R (fun _ => 1) t / volume.real (core v.S v.w) = (1+d.1)^3 := by
  rw [moved_moment a p v.dom.oo.measurableSet h r,setIntegral_const,smul_eq_mul,mul_one,
    mul_div_cancel_right₀ _ (enclosed_pos u).ne']

end Slip

end Outer

end Homology

end Evolution

end WallPath.Nonlinear
end Persist.GraphMetric
end PlasmaLean.Circular.Construction.Flow
