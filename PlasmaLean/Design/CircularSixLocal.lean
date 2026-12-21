/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularSixSolve

/-! # Local persistence for retained shifts -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow
open Set Filter Topology Fields MeasureTheory Real
open scoped Interval
open PolynomialField Vacuum Design.RationalStellarator Real Rotation
open Harmonic Axis Control Forms Contract CircleEquation
open PlasmaLean.Circular.CoilControl.Newton

namespace Persist
open Metric

open RotationSeries

def Persists (S : Set Plane) (T : Plane → Plane) (ρ : Plane → ℝ)
    (H I : ℝ → ℝ) (Ω : ℝ) :=
  ∀ γ : ℝ, 0 < γ → ∃ (P : Angles → Angles) (q : Angles → ℂ) (b D : ℝ),
    HolPatch S T ρ P q ∧ 0 < b ∧ 0 < D ∧ ∀ᶠ ω : ℝ in 𝓝 Ω,
      ω/(2*π) ∈ CoilControl.retained γ 6 →
      ∃ Z : ℂ → Angles, (∀ t : ℝ, RealPair (Z t)) ∧ Periods P Z q ∧
        CloseGraph Z H I (D*|ω-Ω|) ∧ ∀ z : ℂ, |z.im| < b →
          DifferentiableAt ℂ Z z ∧ P (Z z) = Z (z+ω)

theorem persists {S : Set Plane} {T : Plane → Plane} {ρ : Plane → ℝ}
    {H I : ℝ → ℝ} {Ω : ℝ}
    (prep : PreparedGraph S T ρ H I Ω) (hit : IntersectionData T H I) :
    Persists S T ρ H I Ω := by
  intro γ pg
  obtain ⟨P,q,X,b,D,h,pb,pD,_,_,sol⟩ := persists_uniform prep hit γ pg
  refine ⟨P,q,b,D,h,pb,pD,?_⟩
  filter_upwards [sol] with ω hω
  intro hf
  obtain ⟨Z,re,per,near,hol⟩ := hω hf
  exact ⟨Z,re,per,near,fun z hz => ⟨(hol z hz).1,(hol z hz).2.1⟩⟩

end Persist

end PlasmaLean.Circular.Construction.Flow
