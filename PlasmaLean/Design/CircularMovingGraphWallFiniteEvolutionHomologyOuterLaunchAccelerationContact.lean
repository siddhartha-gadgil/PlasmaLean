/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphWallFiniteEvolutionHomologyOuterLaunchAccelerationRate

/-! # A necessary contact inequality with arbitrary tangential slip -/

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

variable {i o : CurvedFace} {Ψ : Space ≃ₜ Space}
    {U J D K W : Set Space} {l μ p q b C : ℝ} {j : Jet K 0}
    {A M G F : Map3} {H : Space → Space}
    {v : TraceVacuum l j A M G F} (u : WallData v H μ p q b i o U J D W Ψ C)
variable {ρ σ γ t s : ℝ} {I : Set ℝ} {Y : Space → Space}

variable {m : Paths} {R : ℝ → Space ≃ₜ Space} {δ L r N : ℝ}
    {V X Z : Space → Space} {Ω : Set Space} {x : Space}

variable {φ : Space → ℝ} {f : ℝ → ℝ × Space}
variable {Q : ℝ → Space ≃ₜ Space} {d : ℝ → Plane → ℝ} {T : ℝ → Plane → Space}


/-- A plane corresponds to λ = 0. With λ positive the support is a
tangent sphere. The vector n may vary with the supporting chart. -/
def cap (n : Space) (κ : ℝ) (x y : Space) := ⟪n,y-x⟫ + κ * ‖y-x‖^2

theorem contact_rate {n n' : ℝ → Space} {n₀ : Space} {κ : ℝ}
    (c : Regular Q) (j : Regular R) (l : Q 0 = Homeomorph.refl _) (z : R 0 = Homeomorph.refl _)
    (d : ∀ t, HasDerivAt n (n' t) t) (e : HasDerivAt n' n₀ 0)
    (p : ∀ᶠ t in 𝓝[>] (0:ℝ), cap (n t) κ (R t x) (Q t x) ≤ 0)
    (q : ∀ᶠ t in 𝓝[>] (0:ℝ), ⟪n 0,label Q R t x - x⟫ ≤ 0) :
    let w := Material.velocity Q 0 x - Material.velocity R 0 x
    ⟪n 0,w⟫ = 0 ∧
    ⟪n 0,acceleration Q 0 x - acceleration R 0 x⟫ + 2 * ⟪n' 0,w⟫ +
      2 * κ * ‖w‖^2 ≤ 0 := by
  let y := fun t => Q t x - R t x
  let v := fun t => Material.velocity Q t x - Material.velocity R t x
  let a := acceleration Q 0 x - acceleration R 0 x
  have b : y 0 = 0 := by simp [y,l,z]
  have m (t) : HasDerivAt y (v t) t := (rate_R c t x).sub (rate_R j t x)
  have h : HasDerivAt v a 0 := (rate_velocity c 0 x).sub (rate_velocity j 0 x)
  let f := fun t => ⟪n t,y t⟫ + κ * ⟪y t,y t⟫
  let g := fun t => ⟪n t,v t⟫ + ⟪n' t,y t⟫ + κ * (⟪y t,v t⟫ + ⟪v t,y t⟫)
  let k := fun t => ⟪n 0,label Q R t x - x⟫
  have d₁ (t) : HasDerivAt f (g t) t :=
    ((d t).inner ℝ (m t)).add (((m t).inner ℝ (m t)).const_mul κ)
  have d₂ : HasDerivAt g (⟪n 0,a⟫ + 2 * ⟪n' 0,v 0⟫ + 2 * κ * ‖v 0‖^2) 0 := by
    have u := (((d 0).inner ℝ h).add (e.inner ℝ (m 0))).add
      ((((m 0).inner ℝ h).add (h.inner ℝ (m 0))).const_mul κ)
    convert u using 1
    rw [b,real_inner_self_eq_norm_sq]
    simp
    ring
  have d₃ : HasDerivAt k (-g 0) 0 := by
    have r := (hasDerivAt_const (0:ℝ) (n 0)).inner ℝ
      ((label_rate c j l z x).sub_const x)
    convert r using 1
    simp [g,b,v,inner_sub_right]
  have p₀ : f 0 = 0 := by simp [f,b]
  have q₀ : k 0 = 0 := by simp [k,label,l,z]
  have u := sign_second d₁ d₂ d₃ (by rw [p₀]; simpa [f,real_inner_self_eq_norm_sq,y,cap] using p)
    (by rw [q₀]; exact q)
  exact ⟨by simpa [g,b,v] using u.1,u.2⟩

end LaunchTest

end Outer

end Homology

end Evolution

end WallPath.Nonlinear
end Persist.GraphMetric
end PlasmaLean.Circular.Construction.Flow
