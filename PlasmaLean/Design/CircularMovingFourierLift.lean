/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingTubeDirichlet
public import PlasmaLean.Design.CircularMovingBoxProduct
public import PlasmaLean.Design.CircularMovingBoxCylinder

/-! # Uniform lifts of weighted Fourier tests on a curved face -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow

open Set Fields Real
open PolynomialField Vacuum Design.RationalStellarator Rotation
open Harmonic Axis Control Forms Contract CircleEquation
open PlasmaLean.Circular.CoilControl.Newton

namespace Persist

open MeasureTheory

open Filter

open Topology Metric

open CurvedFace

open CoilControl.SmoothBoundary

open scoped ContDiff

def modeMass (S : Finset FaceMode) (a : FaceMode → ℂ) :=
  ∑ k ∈ S, Frequency.R k 0 * ‖a k‖^2

theorem CurvedFace.fourier_lift (i : CurvedFace) {K : Set Space} (ck : IsClosed K)
    (off : Disjoint K (range i.toTestFace.map))
    {r : Label} (cr : ContDiff ℝ 2 r) (pr : Periodic r) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (S : Finset FaceMode) (a : FaceMode → ℂ)
      (L : ℂ →L[ℝ] ℝ), ‖L‖ ≤ 1 →
      ∃ f : Space → ℝ, ContDiff ℝ 2 f ∧ HasCompactSupport f ∧
        (∀ x ∈ K, f x = 0) ∧ (∀ q, f (i.toTestFace.map q) = r q * L (facePoly S a q)) ∧
        dirichlet f ≤ C * modeMass S a := by
  obtain ⟨ρ,A,pρ,pA,ext⟩ := i.tube_dirichlet ck off
  obtain ⟨B,pB,flat⟩ := Frequency.flat_collar pρ
  obtain ⟨D,pD,prod⟩ := box_product (cr.of_le (by norm_num : (1 : WithTop ℕ∞) ≤ 2))
  refine ⟨A * (D * ((2*π)^2 * B)),by positivity,?_⟩
  intro S a L hL
  obtain ⟨F,e,c,per,van,ig,h⟩ := flat S a
  let u : BoxPoint → ℝ := fun p => r p.2 * L (F p.1 p.2)
  have cu : ContDiff ℝ 2 u :=
    (cr.comp contDiff_snd).mul (L.contDiff.comp (c.of_le (by simp)))
  have pu (t : ℝ) : Periodic (fun q => u (t,q)) := by
    constructor
    · intro x y
      simp only [u,pr.first,(per t).1]
    · intro x y
      simp only [u,pr.second,(per t).2]
  obtain ⟨f,cf,kf,zf,ef,b⟩ := ext u cu pu (fun t ht q => by simp [u,van t ht])
  refine ⟨f,cf,kf,zf,fun q => by rw [ef]; simp [u,e],b.trans ?_⟩
  have cf₁ : ContDiff ℝ 1 (Function.uncurry F) := c.of_le (by simp)
  have cp := compact_cellBand ρ
  have bd : (∫ p in cellBand ρ, angularDensity u p) ≤
      D * ∫ p in cellBand ρ, boxFirst F p := by
    rw [← integral_const_mul]
    apply setIntegral_mono_on ((angularDensity_cont cu).continuousOn.integrableOn_compact cp)
      ((continuous_const.mul (boxFirst_continuous cf₁)).continuousOn.integrableOn_compact cp)
      cp.measurableSet
    exact fun p hp => prod F cf₁ L hL p hp.2
  rw [mul_assoc A,mul_assoc D,mul_assoc ((2*π)^2)]
  exact mul_le_mul_of_nonneg_left (bd.trans (mul_le_mul_of_nonneg_left
    ((box_cylinder_le cf₁ ig ρ).trans (mul_le_mul_of_nonneg_left h (sq_nonneg _))) pD)) pA.le

end Persist
end PlasmaLean.Circular.Construction.Flow
