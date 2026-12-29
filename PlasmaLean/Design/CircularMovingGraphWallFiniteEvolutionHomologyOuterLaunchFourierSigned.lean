/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphWallFiniteEvolutionHomologyOuterLaunchFunctional

/-! # Signed probes for the boundary pressure functional -/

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




namespace FourierTest

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {M : (Plane → ℝ) → E} {L : (Plane → ℝ) → ℝ}

def probe (k : FaceMode) (z : Plane) : ℝ :=
  (faceWave k z).re - (faceWave k z).im

def signedPart : ℂ →L[ℝ] ℝ := Complex.reCLM - Complex.imCLM

theorem probe_smooth (k : FaceMode) {n : WithTop ℕ∞} :
    ContDiff ℝ n (probe k) :=
  signedPart.contDiff.comp (faceWave_smooth k)

theorem probe_periodic (k : FaceMode) : Periodic (probe k) := by
  have e : probe k = synthesis 6 (atom 6 false k).1 := by
    funext q
    exact (atom_fst 6 false k q).symm
  rw [e]
  exact synthesis_periodic _

theorem probe_bound (k : FaceMode) (z : Plane) :
    ‖probe k z‖ ≤ ‖signedPart‖ * R k 0 ∧
    ‖fderiv ℝ (probe k) z‖ ≤ ‖signedPart‖ * R k 0 := by
  constructor
  · refine (signedPart.le_opNorm (faceWave k z)).trans ?_
    exact mul_le_mul_of_nonneg_left ((faceWave_norm k z).le.trans (one_le _ _)) (norm_nonneg _)
  have e : probe k = signedPart ∘ faceWave k := rfl
  rw [e,(signedPart.hasFDerivAt.comp z ((faceWave_diff k) z).hasFDerivAt).fderiv]
  exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
    (mul_le_mul_of_nonneg_left (faceWave_first_bound k z) (norm_nonneg _))

theorem probe_pair (k : FaceMode) {h : Plane → ℝ} (c : Continuous h) :
    (∫ q, probe k q * h q ∂cellMeasure) = realLoad h k := by
  obtain ⟨n,hn⟩ := mem_square k
  let z : FaceMode → ℝ := Pi.single k 1
  have e : realPoly (square n) z = probe k := by
    funext q
    rw [realPoly_signed (square_symm n),Finset.sum_eq_single_of_mem k hn]
    · simp [z,probe]
    intro l _ ne
    simp [z,ne]
  have p := realLoad_cell (square_symm n) z c
  rw [e,cell_eq (v := fun q => probe k q * h q) ((probe_smooth (n:=2) k).continuous.mul c),
    Finset.sum_eq_single_of_mem k hn] at p
  · simpa [z] using p
  intro l _ ne
  simp [z,ne]

theorem per_smul {f : Plane → ℝ} (p : Periodic f) (r : ℝ) : Periodic (r • f) :=
  ⟨fun x y => by simp [p.first],fun x y => by simp [p.second]⟩

theorem translate_test (a : SmoothOrbit M L) (k : FaceMode) (e : Plane) (t : ℝ) :
    L (fun z => probe k (z+t • e)) =
      L (probe k) * cos (angularRate k e * t) -
      L (probe (-k)) * sin (angularRate k e * t) := by
  let u := cos (angularRate k e * t)
  let v := -sin (angularRate k e * t)
  have h : (fun z => probe k (z+t • e)) = u • probe k + v • probe (-k) := by
    funext z
    simpa only [probe,u,v,Pi.add_apply,Pi.smul_apply,smul_eq_mul,neg_mul,sub_eq_add_neg]
      using signed_translate k z e t
  rw [h,a.add (u • probe k) (v • probe (-k)) (by exact contDiff_const.smul (probe_smooth k))
    (per_smul (probe_periodic _) _) (by exact contDiff_const.smul (probe_smooth (-k)))
    (per_smul (probe_periodic _) _),
    a.smul _ _ (probe_smooth _) (probe_periodic _),
    a.smul _ _ (probe_smooth _) (probe_periodic _)]
  unfold u v
  ring

end FourierTest

end LaunchTest

end Outer

end Homology

end Evolution

end WallPath.Nonlinear
end Persist.GraphMetric
end PlasmaLean.Circular.Construction.Flow
