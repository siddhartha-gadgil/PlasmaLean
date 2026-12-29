/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphWallFiniteReducedWeighted

/-! # Explicit kinetic thresholds for slope and fifth-moment control -/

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

namespace Reduced

open Material WallVacuum FiniteLift

open Evolution

variable {i o : CurvedFace} {Ψ : Space ≃ₜ Space}
    {U J D K W : Set Space} {l μ p q b C : ℝ} {j : Jet K 0}
    {A M G F : Map3} {H : Space → Space}
    {v : TraceVacuum l j A M G F} (u : WallData v H μ p q b i o U J D W Ψ C)
variable {ρ σ γ t s : ℝ} {I : Set ℝ} {Y : Space → Space}

variable {m : Paths}


variable {ε δ B : ℝ}

/-- A direct pointwise consequence, in the fixed reference angular charts. -/
theorem Slope.pointwise (e : Slope v H W μ p q i o Ψ δ B)
    (sol : Solution v H W μ p q ρ σ γ m I) (ki : IsCompact I) (c : Convex ℝ I)
    (d : UniqueDiffOn ℝ I) (z : 0 ∈ I) (ht : t ∈ I) {f g : Label}
    (cf : FiniteLift.Regular f) (cg : FiniteLift.Regular g) (a : distance f g ≤ δ)
    (w : Graphs i o Ψ W f g (m.gap t)) (x y : Plane) :
    (max ‖f x‖ ‖fderiv ℝ f x‖ + max ‖g y‖ ‖fderiv ℝ g y‖)^3 ≤
      B * distance f g * Evolution.motionEnergy v μ ρ σ m 0 := by
  have p := (norm_nonneg _).trans (le_max_left ‖f x‖ ‖fderiv ℝ f x‖)
  have q := (norm_nonneg _).trans (le_max_left ‖g y‖ ‖fderiv ℝ g y‖)
  exact (pow_le_pow_left₀ (add_nonneg p q) (add_le_add
    (max_le (cf.value x) (cf.derivative x)) (max_le (cg.value y) (cg.derivative y))) 3).trans
      (e sol ki c d z t ht _ _ cf cg a w)

/-- A fifth moment bounded by M permits an explicit threshold
proportional to ε¹¹/M⁹. -/
theorem Slope.no_exit_fifth (e : Slope v H W μ p q i o Ψ δ B)
    (pe : ε ∈ Ioc (0:ℝ) δ) {D : ℝ} (pD : 0 < D)
    {T : ℝ} (pt : 0 < T) (sol : Solution v H W μ p q ρ σ γ m (Icc 0 T))
    (small : 4096 * D^9 * B * Evolution.motionEnergy v μ ρ σ m 0 < ε^11)
    (f g : ℝ → Label) (c : ContinuousOn (fun t => distance (f t) (g t)) (Icc 0 T))
    (start : distance (f 0) (g 0) < ε)
    (data : ∀ t ∈ Icc (0:ℝ) T, distance (f t) (g t) = ε →
      FiniteLift.Regular (f t) ∧ FiniteLift.Regular (g t) ∧
      Graphs i o Ψ W (f t) (g t) (m.gap t) ∧ size 5 (f t) + size 5 (g t) ≤ D) :
    ∀ t ∈ Icc (0:ℝ) T, distance (f t) (g t) < ε := by
  let L := 2*D/ε
  have pε := pe.1
  have pL : 0 < L := by unfold L; positivity
  apply e.no_exit pe pL (half_pos pε) pt sol _ f g c start
  · intro t ht hit
    obtain ⟨cf,cg,k,m⟩ := data t ht hit
    refine ⟨cf,cg,k,?_⟩
    apply le_of_mul_le_mul_left _ pL
    have h : L*ε = 2*D := div_mul_cancel₀ _ pε.ne'
    linarith only [h,m,fifth cf L,fifth cg L]
  unfold L
  field_simp
  linarith only [small]

end Reduced
end Nonlinear
end WallPath
end GraphMetric
end Persist
end PlasmaLean.Circular.Construction.Flow
