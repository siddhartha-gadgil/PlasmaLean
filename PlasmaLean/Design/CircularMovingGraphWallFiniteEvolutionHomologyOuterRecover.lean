/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphWallFiniteEvolutionHomologyOuterMomentValues

/-! # Reconstruction of affine surface parameters from unlabeled moments -/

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


def dilate (D : Set Space) (R : ℝ → Space ≃ₜ Space) (t : ℝ) :=
  (moment D R (fun _ => 1) t / volume.real D)^((↑(3:ℕ) : ℝ)⁻¹)

def params (D : Set Space) (R : ℝ → Space ≃ₜ Space) (t : ℝ) : ℝ × Space :=
  (dilate D R t - 1,WithLp.toLp 2 (fun k : Fin 3 =>
    (moment D R (EuclideanSpace.proj k) t / dilate D R t ^ 3 -
      dilate D R t * (∫ x in D, EuclideanSpace.proj k x)) / volume.real D))

include u

theorem recover_region (a : Regular R) (p : Oriented R t (core v.S v.w))
    (h : R t '' core v.S v.w = move d '' core v.S v.w) (r : 0 < 1+d.1) :
    params (core v.S v.w) R t = d := by
  have e : dilate (core v.S v.w) R t = 1+d.1 := by
    rw [dilate,moved_volume u a p h r,Real.pow_rpow_inv_natCast r.le (by decide)]
  apply Prod.ext
  · simp [params,e]
  ext k
  simp only [params,WithLp.ofLp_toLp,e,moved_coordinate a p v.dom.oo.measurableSet v.dom.co h r]
  rw [mul_div_cancel_left₀ _ (pow_pos r 3).ne',add_comm,add_sub_cancel_right,
    mul_div_cancel_left₀ _ (enclosed_pos u).ne']

theorem smooth_params (a : Regular R) (p : Oriented R t (core v.S v.w))
    (h : 0 < moment (core v.S v.w) R (fun _ => 1) t / volume.real (core v.S v.w)) :
    ContDiffAt ℝ 2 (params (core v.S v.w) R) t := by
  have z : ContDiffAt ℝ 2 (dilate (core v.S v.w) R) t :=
    ((smooth_moment u a p (contDiff_const (c:=(1:ℝ)))).div_const _).rpow_const_of_ne h.ne'
  have n : 0 < dilate (core v.S v.w) R t := Real.rpow_pos_of_pos h _
  refine (z.sub contDiffAt_const).prodMk ((contDiffAt_piLp 2).mpr ?_)
  intro k
  have c := smooth_moment u a p (EuclideanSpace.proj (𝕜:=ℝ) k).contDiff
  exact ((c.div (z.pow 3) (pow_pos n 3).ne').sub (z.mul contDiffAt_const)).div_const _

theorem recover (a : MotionOn v W m I) (i : t ∈ I) (h : Shape v m t d) (r : 0 < 1+d.1) :
    params (core v.S v.w) m.gap t = d ∧ ContDiffAt ℝ 2 (params (core v.S v.w) m.gap) t := by
  have p : Oriented m.gap t (core v.S v.w) := fun x _ => Gap.positive (a.chart _ i) x
  have y := image_shape u h r
  exact ⟨recover_region u a.gap p y r,
    smooth_params u a.gap p ((moved_volume u a.gap p y r).symm ▸ pow_pos r 3)⟩

end Slip

end Outer

end Homology

end Evolution

end WallPath.Nonlinear
end Persist.GraphMetric
end PlasmaLean.Circular.Construction.Flow
