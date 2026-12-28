/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphWallFiniteMass

/-! # A finite energy bound on one fixed cell -/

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

variable {B V U : Space → Space} {x : Space} {D : Set Space}
variable {p γ h K : ℝ}

variable {n : Space → ℝ}

/-- All the linear terms, and the quadratic shape contribution that
reduces to the two curvature jumps after summation. -/
def surface (V B U : Space → Space) (n : Space → ℝ) (p γ : ℝ) (x : Space) :=
  2*first V B p x + (second V B p x - ‖frozen V B x‖^2) +
    2*pairing V B U x + 2*p*γ/(γ-1)*(n x-1)

def compression (V : Space → Space) (n : Space → ℝ) (p γ : ℝ) (x : Space) :=
  heat p γ (pathJac V 1 x) (n x)

theorem side_small (s : Side D B) (cv : ContDiff ℝ 2 V) (a : Size V h)
    (k : 0 ≤ K) (l : h ≤ 1) (tiny : 2*(2+K)*h ≤ 1/4)
    (t : Uniform D B p K) (pg : 1 < γ) (U : Space → Space) (n : Space → ℝ)
    (hx : x ∈ D) :
    surface V B U n p γ x + 3/4*‖response V B U x‖^2 +
      compression V n p γ x - cubic K*h^3 ≤
      stored V B U n p γ x - initial B p γ x := by
  have ph := (norm_nonneg _).trans (a x).1
  have b := t cv a l x hx
  have j : 0 < pathJac V 1 x := by
    linarith only [(abs_le.mp b.jac).1,tiny,ph,mul_nonneg k ph]
  obtain ⟨Ω,op,sub,c⟩ := s.ext
  have db := (c.contDiffAt (op.mem_nhds (sub (subset_closure hx)))).differentiableAt one_ne_zero
  have dv := cv.differentiable (by norm_num) x
  apply le_trans _ (lower U n p pg db dv (s.curl x hx) (s.div x hx) j)
  unfold surface compression
  linarith only [b.error_bound U ph k db dv (s.div x hx),
    mul_le_mul_of_nonneg_right tiny (sq_nonneg ‖response V B U x‖)]

theorem frozen_mem (s : Side D B) (cv : ContDiff ℝ 1 V) :
    MemLp (frozen V B) 2 (volume.restrict D) := by
  obtain ⟨Ω,op,sub,c⟩ := s.ext
  exact (shell_mem s.cp (slip_frozen_cont cv op sub c)).mono_measure
    (Measure.restrict_mono subset_closure le_rfl)

theorem compression_int (s : Side D B) (m : Mass D γ n)
    (cv : ContDiff ℝ 2 V) (j : ∀ x, 0 < pathJac V 1 x) (p : ℝ) :
    IntegrableOn (compression V n p γ) D := by
  have i := side_int s (cj cv).continuousOn
  exact (((heat_int s m cv (fun x _ => j x)).sub i).sub
    ((m.mem.sub i).const_mul γ)).const_mul _

theorem compression_pos (m : Mass D γ n) (j : ∀ x, 0 < pathJac V 1 x)
    (pg : 1 < γ) (pp : 0 ≤ p) :
    0 ≤ ∫ x in D, compression V n p γ x :=
  integral_nonneg_of_ae (m.pos.mono fun x hx => heat_nonneg pp pg (j x) hx)

theorem initial_int (s : Side D B) (p γ : ℝ) : IntegrableOn (initial B p γ) D :=
  side_int s ((s.cont.norm.pow 2).add continuousOn_const)

end Nonlinear
end WallPath
end GraphMetric
end Persist
end PlasmaLean.Circular.Construction.Flow
