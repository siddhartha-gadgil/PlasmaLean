/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphCoilIdealHigh
public import PlasmaLean.Design.CircularWallDensity

/-! # Finite index for families of ideal displacements -/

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



open Stress Fields.CylAlgebra

open TraceProduct



open Fields.QSRank
variable {K : Set Space} {n : ℕ} {j : Jet K n} {A B D E : Map3} {l : ℝ}


open scoped ComplexConjugate
variable {X : Type} [AddCommGroup X] [Module ℝ X]

def traceMap (L : Finset FaceMode) (h : X →ₗ[ℝ] Label) (ch : ∀ x, Continuous (h x)) :
    X →ₗ[ℝ] (↥L → ℂ) where
  toFun x r := loadCoeff (h x) r
  map_add' x y := by
    funext r
    change loadCoeff (h (x+y)) r = loadCoeff (h x) r + loadCoeff (h y) r
    rw [map_add]
    have c (z : X) : Continuous (fun q => (h z q : ℂ) * conj (faceWave r q)) :=
      (Complex.continuous_ofReal.comp (ch z)).mul (faceWave_diff r).continuous.star
    simp only [loadCoeff,Pi.add_apply,Complex.ofReal_add,add_mul]
    exact faceMean_add (c x) (c y)
  map_smul' a x := by
    funext r
    change loadCoeff (h (a • x)) r = a • loadCoeff (h x) r
    rw [map_smul,Complex.real_smul]
    simp only [loadCoeff,Pi.smul_apply,smul_eq_mul,Complex.ofReal_mul,mul_assoc]
    exact faceMean_mul _ _


def Negative (v : TraceVacuum l j A B D E) (H : Space → Space)
    (N M : Map3) (μ p q : ℝ) (h k : Label) :=
  ∃ (V W Z : Space → Space) (γ : ℝ), 0 ≤ γ ∧ ContDiff ℝ 1 V ∧ ContDiff ℝ 1 W ∧
    (∀ r, ⟪V (Forms.torusMap v.R v.z r),N r⟫ = h r) ∧
    (∀ r, ⟪W (Forms.torusMap v.R v.z r),N r⟫ = h r) ∧
    (∀ r, ⟪W (Forms.torusMap v.S v.w r),M r⟫ = k r) ∧
    ExteriorTest v H k Z ∧ movedQuadratic v H N M h k V W Z μ γ p q < 0

variable {v : TraceVacuum l j A B D E} {H : Space → Space}
    {N M : Map3} {μ p q : ℝ}

theorem IdealHigh.finite_index (hi : IdealHigh v H N M μ p q) :
    ∃ d : ℕ, ∀ {Y : Type} [AddCommGroup Y] [Module ℝ Y]
      (h k : Y →ₗ[ℝ] Label), (∀ x, ContDiff ℝ 1 (h x)) → (∀ x, Periodic (h x)) →
      (∀ x, ContDiff ℝ 1 (k x)) → (∀ x, Periodic (k x)) →
      (∀ x, x ≠ 0 → Negative v H N M μ p q (h x) (k x)) →
      FiniteDimensional ℝ Y ∧ Module.finrank ℝ Y ≤ d := by
  obtain ⟨L,C,_,est⟩ := hi
  refine ⟨4*L.card,?_⟩
  intro Y inst mod h k ch ph ck pk neg
  let T := (traceMap L h fun x => (ch x).continuous).prod
    (traceMap L k fun x => (ck x).continuous)
  have inj : Function.Injective T := by
    apply (injective_iff_map_eq_zero T).mpr
    intro x z
    by_contra nz
    obtain ⟨V,W,Z,γ,pg,cv,cw,pi,pw,po,ext,bad⟩ := neg x nz
    have zh (r) (hr : r ∈ L) : loadCoeff (h x) r = 0 :=
      congrFun (congrArg Prod.fst z) ⟨r,hr⟩
    have zk (r) (hr : r ∈ L) : loadCoeff (k x) r = 0 :=
      congrFun (congrArg Prod.snd z) ⟨r,hr⟩
    exact bad.not_ge (est _ _ (ch x) (ph x) (ck x) (pk x) zh zk
      V W Z cv cw pi pw po ext γ pg).1
  refine ⟨FiniteDimensional.of_injective T inj,?_⟩
  apply (LinearMap.finrank_le_finrank_of_injective inj).trans
  rw [Module.finrank_prod,Module.finrank_pi_fintype]
  simp [Complex.finrank_real_complex]
  omega

end Persist.GraphMetric
end PlasmaLean.Circular.Construction.Flow
