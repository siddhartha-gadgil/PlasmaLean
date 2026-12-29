/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphWallFiniteEvolutionHomologyOuterLaunchQuadraticShell

/-! # Strict logarithmic convexity of the total pressure at release -/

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

namespace Quadratic

variable {i o : CurvedFace} {Ψ : Space ≃ₜ Space}
    {U J D K W : Set Space} {l μ p q b C : ℝ} {j : Jet K 0}
    {A M G F : Map3} {H : Space → Space}
    {v : TraceVacuum l j A M G F} (u : WallData v H μ p q b i o U J D W Ψ C)
variable {ρ σ γ t s : ℝ} {I : Set ℝ} {Y : Space → Space}

variable {m : Paths} {R : ℝ → Space ≃ₜ Space} {δ L r N : ℝ}
    {V X Z : Space → Space} {Ω : Set Space} {x : Space}

variable {φ : Space → ℝ} {f : ℝ → ℝ × Space}
variable {Q : ℝ → Space ≃ₜ Space} {d : ℝ → Plane → ℝ} {T : ℝ → Plane → Space}

variable {z : Plane} {a : ℝ × Space}


variable {β k h : ℝ} {B : Space}

def determinant (P : ℝ → ℝ) := P 0 * deriv (deriv P) 0 - (deriv P 0)^2

theorem determinant_identity (β γ : ℝ) (B : Space) (k h : ℝ) :
    (‖B‖^2/2+β)*affineBend β γ B k h - (affineRate β γ B k h)^2 =
      (‖B‖^2/2+β) * (‖B‖^2*(k^2+h^2)+β*γ*(2*k^2+h^2)) +
      ‖B‖^2/2*β*(2*(k+h)-γ*(2*k+h))^2 := by
  unfold affineRate affineBend
  ring

theorem determinant_lower (b : 0 < β) (γ : ℝ) (B : Space) (k h : ℝ) :
    (‖B‖^2/2+β) * β * γ * (2*k^2+h^2) ≤
      (‖B‖^2/2+β)*affineBend β γ B k h - (affineRate β γ B k h)^2 := by
  rw [determinant_identity]
  apply le_add_of_le_of_nonneg _ (by positivity)
  rw [mul_add (‖B‖^2/2+β)]
  apply le_add_of_nonneg_of_le (by positivity)
  exact le_of_eq (by ring)

include u

theorem convex_pressure (w : Solution v H W μ p q ρ σ γ m I) (j : 0 ∈ I)
    (hm : 0 < μ*q) (c : Cubic m.shell)
    (e : EqOn (Material.velocity m.shell 0) (Outer.Affine.change a)
      (range (Forms.torusMap v.S v.w))) (z : Plane) :
    let P := surfaceLoad u m.shell γ z
    P 0 * (μ*q) * γ * (2*a.1^2+(normalStrain Ψ o m.shell z)^2) ≤ determinant P := by
  have i := affine_jet u w j (left_ne_zero_of_mul hm.ne') c e z
  dsimp only [determinant]
  rw [i.value,i.slope,i.twice.deriv]
  exact determinant_lower hm γ _ _ _

theorem strict_pressure (pm : 0 < μ) (pq : q ≤ p) (p₀ : 0 < q)
    (w : Solution v H W μ p q ρ σ γ m I) (j : 0 ∈ I)
    (hn : IsPreconnected I) (n : I.Nontrivial) (c : Cubic m.shell)
    (e : EqOn (Material.velocity m.shell 0) (Outer.Affine.change a)
      (range (Forms.torusMap v.S v.w))) (l : a ≠ 0) :
    ∃ z, 0 < determinant (surfaceLoad u m.shell γ z) := by
  obtain ⟨z,k⟩ := normal_strain_positive u pm.le pq p₀.le w hn j n e l
  have r : normalStrain Ψ o m.shell z - a.1 ≠ 0 := by
    dsimp only [normalStrain,grad]
    rw [u.last]
    exact left_ne_zero_of_mul k.ne'
  have f : 0 < 2*a.1^2+(normalStrain Ψ o m.shell z)^2 := by
    by_cases t : a.1 = 0
    · rw [t,sub_zero] at r
      positivity
    positivity
  have v₀ : 0 < surfaceLoad u m.shell γ z 0 :=
    (affine_jet u w j pm.ne' c e z).value.symm ▸ by positivity
  have b := zero_lt_one.trans w.adiabatic
  exact ⟨z,lt_of_lt_of_le (by positivity)
    (convex_pressure u w j (mul_pos pm p₀) c e z)⟩

end Quadratic

end LaunchTest

end Outer

end Homology

end Evolution

end WallPath.Nonlinear
end Persist.GraphMetric
end PlasmaLean.Circular.Construction.Flow
