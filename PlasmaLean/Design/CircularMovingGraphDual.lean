/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphGram

/-! # Spectral reconstruction from the two tangential measurements -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow
open Set Filter Topology Fields MeasureTheory Real
open scoped Interval
open PolynomialField Vacuum Design.RationalStellarator Real Rotation
open Harmonic Axis Control Forms Contract CircleEquation
open PlasmaLean.Circular.CoilControl.Newton

namespace Persist.GraphMetric

open PhaseData Frequency CoilControl CoilControl.SmoothBoundary
open CurvedFace
open scoped RealInnerProductSpace
open AmbientShift
open scoped ContDiff

open Metric


open Frequency


variable {s : ℕ} (hs : 4 ≤ s)

def modeScale (a : ScalarModes) (A : VectorModes) : VectorModes :=
  fun j => spectral_mul hs a (A j)

theorem modeScale_eval (a : ScalarModes) (A : VectorModes) (q : Plane) :
    vectorEval hs q (modeScale hs a A) = evaluate hs q a • vectorEval hs q A := by
  ext j
  exact spectral_mul_apply hs a (A j) q

theorem modeDot_eval (A B : VectorModes) (q : Plane) :
    evaluate hs q (vectorDot hs A B) = ⟪vectorEval hs q A,vectorEval hs q B⟫ :=
  (spectralTrace hs).dot_eval q A B

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

theorem smooth_scale {a : X → ScalarModes} {A : X → VectorModes}
    (ca : ContDiffAt ℝ 1 a 0) (cA : ContDiffAt ℝ 1 A 0) :
    ContDiffAt ℝ 1 (fun x => modeScale hs (a x) (A x)) 0 := by
  apply contDiffAt_pi.mpr
  intro j
  exact ((spectral_mul hs).contDiff.contDiffAt.comp 0 ca).clm_apply
    (contDiffAt_pi.mp cA j)

theorem smooth_dot {A B : X → VectorModes} (ca : ContDiffAt ℝ 1 A 0)
    (cb : ContDiffAt ℝ 1 B 0) :
    ContDiffAt ℝ 1 (fun x => vectorDot hs (A x) (B x)) 0 :=
  ((vectorDot hs).contDiff.contDiffAt.comp 0 ca).clm_apply cb

theorem smooth_product {a b : X → ScalarModes} (ca : ContDiffAt ℝ 1 a 0)
    (cb : ContDiffAt ℝ 1 b 0) :
    ContDiffAt ℝ 1 (fun x => spectral_mul hs (a x) (b x)) 0 :=
  ((spectral_mul hs).contDiff.contDiffAt.comp 0 ca).clm_apply cb

theorem tangent_reconstruct (L : Plane →L[ℝ] Space) (v : Plane) (r : ℝ)
    (A B : Space) (ea : L (1,0) = A) (eb : L (0,1) = B)
    (h : (⟪A,A⟫ * ⟪B,B⟫ - ⟪A,B⟫ * ⟪A,B⟫) * r = 1) :
    ⟪L v,A⟫ • (r • (⟪B,B⟫ • A - ⟪A,B⟫ • B)) +
    ⟪L v,B⟫ • (r • (⟪A,A⟫ • B - ⟪A,B⟫ • A)) = L v := by
  have e : L v = v.1 • A + v.2 • B := by
    rw [← ea,← eb,← map_smul,← map_smul,← map_add]
    congr 1
    ext <;> simp
  rw [e,inner_add_left,inner_add_left,real_inner_smul_left,real_inner_smul_left,
    real_inner_smul_left,real_inner_smul_left,real_inner_comm A B]
  conv_rhs => rw [← one_smul ℝ (v.1 • A + v.2 • B),← h]
  module

end Persist.GraphMetric
end PlasmaLean.Circular.Construction.Flow
