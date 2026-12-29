/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphWallFiniteEvolutionHomologyOuterLaunchRetune

/-! # Sharpness of every finite collection of scalar launch tests -/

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
variable {d : ℝ × Space}


/-- A launch with unchanged sheet velocity, supported in the chosen
neighborhood, satisfying all instantaneous equations. -/
structure SameTrace (v : TraceVacuum l j A M G F) (H : Space → Space) (Ω W : Set Space)
    (μ p q ρ σ γ : ℝ) (X Y : Space → Space) : Prop where
  smooth : ContDiff ℝ 2 X
  compact : HasCompactSupport X
  support : tsupport X ⊆ Ω ∩ W ∩ (closure (core v.R v.z))ᶜ
  agrees : EqOn X Y (range (Forms.torusMap v.S v.w))
  instant : ∃ R, MotionOn v W (Drift.paths R) univ ∧
      Solution v H W μ p q ρ σ γ (Drift.paths R) {0} ∧
      (∀ᶠ t in 𝓝 (0:ℝ), ∀ x, R t x = x + t • X x) ∧
      Material.velocity R 0 = X ∧ Material.acceleration R 0 = 0

variable (pr : 0 < ρ) (ps : 0 < σ) (pg : 1 < γ)
    (k : ∀ y, 0 < ‖v.G (movedPoint Ψ o y)‖^2 + μ*q*γ)
    (c : ContDiff ℝ 2 Y) (n : 0 < budget Ψ o Y)
    (a : IsOpen Ω) (h : frontier (core v.S v.w) ⊆ Ω)
include u pr ps pg k c n a h

/-- Every auxiliary lift of the specified normal velocity sees the same
change of response. Any prescribed change, of either sign, can be attained
by adjusting only the normal derivative at the sheet. -/
theorem prescribe (r : ℝ) :
    ∃ X, SameTrace v H Ω W μ p q ρ σ γ X Y ∧
      ∀ V, ContDiff ℝ 1 V → trace Ψ o V = trace Ψ o Y →
        response Ψ o v X V μ p q γ = response Ψ o v Y V μ p q γ + r := by
  let A := ∫ y, leverage Ψ o v.G Y (μ*q*γ) y ∂cellMeasure
  have e : 0 < A := leverage_pos u c.continuous n k
  obtain ⟨X,g,l,b,j,_,d⟩ := retune u c (r/A) a h
  refine ⟨X,⟨g,l,b,j,unrestricted u pr ps pg g l (fun _ w => (b w).1.2)⟩,?_⟩
  intro V t f
  rw [d V t f γ,div_mul_cancel₀ _ e.ne']

theorem attained (r : ℝ) :
    ∃ X, SameTrace v H Ω W μ p q ρ σ γ X Y ∧ response Ψ o v X Y μ p q γ = r := by
  obtain ⟨X,d,l⟩ := prescribe u pr ps pg k c n a h
    (r - response Ψ o v Y Y μ p q γ)
  exact ⟨X,d,by rw [l Y (c.of_le (by norm_num)) rfl,add_sub_cancel]⟩

/-- In particular, no finite collection of launch inequalities by
itself restricts the possible outer normal traces. -/
theorem finite_tests (F : Set (Space → Space)) (f : F.Finite) (r : ℝ) :
    ∃ X, SameTrace v H Ω W μ p q ρ σ γ X Y ∧
      ∀ V ∈ F, ContDiff ℝ 1 V → trace Ψ o V = trace Ψ o Y →
        budget Ψ o V + r < response Ψ o v X V μ p q γ := by
  obtain ⟨L,b⟩ := (f.image (fun V => budget Ψ o V - response Ψ o v Y V μ p q γ)).bddAbove
  obtain ⟨X,d,l⟩ := prescribe u pr ps pg k c n a h (L+r+1)
  refine ⟨X,d,?_⟩
  intro V e g j
  have p : budget Ψ o V - response Ψ o v Y V μ p q γ ≤ L := b (mem_image_of_mem _ e)
  rw [l V g j]
  linarith only [p]

end LaunchTest

end Outer

end Homology

end Evolution

end WallPath.Nonlinear
end Persist.GraphMetric
end PlasmaLean.Circular.Construction.Flow
