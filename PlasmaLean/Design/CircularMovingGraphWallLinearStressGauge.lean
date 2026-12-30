/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphWallLinearStressMismatch

/-! # Continuous magnetic variations with a classical curl modulo a gradient -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow
open Set Filter Topology Fields MeasureTheory Real
open scoped Interval
open PolynomialField Vacuum Design.RationalStellarator Real Rotation
open Harmonic Axis Control Forms Contract CircleEquation
open PlasmaLean.Circular.CoilControl.Newton

namespace Persist.GraphMetric
open PhaseData Frequency CoilControl CoilControl.SmoothBoundary CurvedFace
open scoped RealInnerProductSpace ContDiff
open Fields.QSRank
namespace WallLinear
open WallClose

namespace Stress
open Audit


variable {D : Set Space} {B Z V : Space → Space} {μ τ ρ : ℝ}
variable {Q w : ShellL2 D} {d : L2box D ℝ}

/-- A C² displacement in a C¹ curl-free background need only have a
continuous magnetic variation. The missing derivative occurs in a gradient.
The distributional curl is therefore the curl of a C¹ field. -/
structure Gauge (Q : ShellL2 D) (d : L2box D ℝ) where
  base : Space → Space
  potential : Space → ℝ
  div : Space → ℝ
  magnetic : ContDiff ℝ 1 base
  scalar : ContDiff ℝ 1 potential
  support : HasCompactSupport potential
  smooth : ContDiff ℝ 1 div
  read : (Q : Space → Space) =ᵐ[volume.restrict D] (base - _root_.gradient potential)
  strain : (d : Space → ℝ) =ᵐ[volume.restrict D] div

namespace Gauge

variable (A : Gauge Q d)

def q := A.base - _root_.gradient A.potential

theorem continuous : Continuous A.q :=
  A.magnetic.continuous.sub ((InnerProductSpace.toDual ℝ Space).symm.continuous.comp
    (A.scalar.continuous_fderiv one_ne_zero))

/-- The field on the right gives the physical curl even when the spatial
derivatives of the full magnetic variation exist only in distributions. -/
def momentum (B : Space → Space) (w : ShellL2 D) (μ τ ρ : ℝ) :=
  ∀ᵐ x ∂volume.restrict D, force B A.base A.div μ τ x + ρ • w x = 0

def trace (Ψ : Space ≃ₜ Space) (i : CurvedFace) (B : Space → Space)
    (μ τ : ℝ) := pressure B A.q A.div μ τ ∘ movedPoint Ψ i

structure Recovery (A : Gauge Q d) where
  fields : ℕ → ShellL2 D
  state : ∀ n, Regular (fields n) d
  div : ∀ n, (state n).div = A.div
  curl : ∀ n, fieldCurl (state n).q = fieldCurl A.base
  convergence : ∀ x, Tendsto (fun z : ℕ × Space => (state z.1).q z.2)
    (atTop ×ˢ 𝓝 x) (𝓝 (A.q x))

/-- Approximate the potential alone, keeping the curl and the pressure
variation unchanged at every step. -/
theorem recover (cp : IsCompact (closure D)) : Nonempty (Recovery A) := by
  obtain ⟨f,c,h⟩ := WallPath.smooth_potential A.scalar A.support
  let u (n : ℕ) := A.base - _root_.gradient (f n)
  have m n : ContDiff ℝ 1 (u n) := A.magnetic.sub (gradient_test (c n)).1
  let R n : Regular ((mem cp (m n).continuous).toLp (u n)) d :=
    ⟨u n,A.div,m n,A.smooth,(mem cp (m n).continuous).coeFn_toLp,A.strain⟩
  refine ⟨_,R,fun _ => rfl,?_,?_⟩
  · intro n
    funext x
    change fieldCurl (A.base - _root_.gradient (f n)) x = _
    rw [fieldCurl,fderiv_sub (A.magnetic.differentiable one_ne_zero x)
      ((gradient_test (c n)).1.differentiable one_ne_zero x),Forms.curlOp_eq_curl]
    have g := (gradient_test (c n)).2 x
    rw [Forms.curlOp_eq_curl] at g
    exact (map_sub curlCLM _ _).trans (by
      rw [show curlCLM _ = 0 from g,sub_zero,fieldCurl,Forms.curlOp_eq_curl]; rfl)
  intro x
  exact ((A.magnetic.continuous.tendsto x).comp tendsto_snd).sub (h x)

end Gauge

end Stress
end WallLinear
end Persist.GraphMetric
end PlasmaLean.Circular.Construction.Flow
