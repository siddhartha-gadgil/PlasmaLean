/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGauge
public import PlasmaLean.Design.CircularMovingInterpolate
public import PlasmaLean.Design.CircularMovingSeed

/-! # A balanced family of interpolated Hamiltonians -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.CoilControl.Newton
open Set Filter Topology Fields MeasureTheory Real
open scoped ContDiff Interval NNReal

open Metric




open JetData


abbrev SliceHam := Angles → Angles → ℂ

structure GaugePair (q : Plan) (x y D A B J Q : ℝ) where
  Hy : SliceHam
  Hx : SliceHam
  H₀ : SliceHam
  Vy : SliceHam
  Vx : SliceHam
  V₀ : SliceHam
  Q₀ : Angular
  continuous : Continuous (fun p : ℝ × ℝ => Q₀ (p.1,p.2))
  average : mean Q₀ = (Q:ℂ)
  radius : q.ρ = 4
  lt : y < x
  pd : 0 < D
  h₀ : ∀ v ∈ strip q.s, H₀ v (v.1,0) = 0
  v₀ : ∀ v ∈ strip q.s, V₀ v (v.1,0) = (y:ℂ)-D
  q₀ : ∀ v ∈ strip q.s, fderiv ℂ (V₀ v) (v.1,0) (0,1) = Q₀ v
  dy : ∀ v ∈ strip q.s, DifferentiableAt ℂ (Vy v) (v.1,0)
  dx : ∀ v ∈ strip q.s, DifferentiableAt ℂ (Vx v) (v.1,0)
  d₀ : ∀ v ∈ strip q.s, DifferentiableAt ℂ (V₀ v) (v.1,0)
  hy : ∀ v ∈ strip q.s, ‖Hy v (v.1,0)‖ ≤ A*D^2
  hd : ∀ v ∈ strip q.s, ‖Hx v (v.1,0)-Hy v (v.1,0)‖ ≤ (x-y)*(A*D)
  vy : ∀ v ∈ strip q.s, ‖Vy v (v.1,0)-y‖ ≤ B*D^2
  vd : ∀ v ∈ strip q.s, ‖(Vx v (v.1,0)-x)-(Vy v (v.1,0)-y)‖ ≤ (x-y)*(B*D)
  qy : ∀ v ∈ strip q.s, ‖fderiv ℂ (Vy v) (v.1,0) (0,1)-Q₀ v‖ ≤ J*D
  qd : ∀ v ∈ strip q.s, ‖fderiv ℂ (Vx v) (v.1,0) (0,1)-fderiv ℂ (Vy v) (v.1,0) (0,1)‖ ≤ (x-y)*J

namespace GaugePair

variable {q : Plan} {x y D A B J Q : ℝ} (g : GaugePair q x y D A B J Q)

def setup : Setup q :=
  flatSetup q (y-D) (pencilField ((x-y)/D) g.Hy g.Hx g.H₀)
    (pencilField ((x-y)/D) g.Vy g.Vx g.V₀) (by
      intro v hv
      simp only [pencilField,pencil_zero,Complex.ofReal_sub]
      exact ⟨g.h₀ v hv,g.v₀ v hv⟩)

theorem bounds {freq : ℝ} (close : |y-freq| ≤ D) :
    g.setup.SeedBounds freq D (81*A) (81*B) (81*J) 6 Q
      (fun z => (y:ℂ)+(z-1)*D-freq) g.Q₀ := by
  have all (z : ℂ) (hz : z ∈ ball (0:ℂ) q.ρ) (v : Angles) (hv : v ∈ strip q.s) :=
    pencil_seed g.lt g.pd v (g.h₀ v hv) (g.v₀ v hv) (g.q₀ v hv)
      (g.dy v hv) (g.dx v hv) (g.d₀ v hv) (g.hy v hv) (g.hd v hv) (g.vy v hv)
      (g.vd v hv) (g.qy v hv) (g.qd v hv) (show z ∈ ball (0:ℂ) 4 by rwa [← g.radius])
  refine ⟨fun z _ v _ => flat_state z v,g.continuous,g.average,?_,
    fun z hz v hv => (all z hz v hv).1,?_,fun z hz v hv => (all z hz v hv).2.2⟩
  · intro z hz
    rw [add_sub_right_comm]
    apply (norm_add_le _ _).trans
    rw [← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs,norm_mul,
      Complex.norm_real,Real.norm_eq_abs,abs_of_pos g.pd]
    have b := norm_sub_le z 1
    rw [norm_one] at b
    rw [g.radius,mem_ball_zero_iff] at hz
    linarith [mul_le_mul_of_nonneg_right (show ‖z-1‖ ≤ 5 by linarith) g.pd.le]
  intro z hz v hv
  rw [show g.setup.V z v (v.1,0) - (freq:ℂ) - ((y:ℂ)+(z-1)*D-freq) =
      g.setup.V z v (v.1,0) - ((y:ℂ)+(z-1)*D) by ring]
  exact (all z hz v hv).2.1

end GaugePair
end PlasmaLean.Circular.CoilControl.Newton
