/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphWallFiniteReducedControl

/-! # Uniform displacement and slope from the launch energy -/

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


variable {f g : Label} {δ E : ℝ}

/-- The energy loss bounds the cube of the first Fourier moment. -/
theorem steepness (i o : CurvedFace) :
    ∃ A ≥ (0:ℝ), ∀ f g : Label, FiniteLift.Regular f → FiniteLift.Regular g →
      (size 1 f + size 1 g)^3 ≤ A * distance f g * (i.loadHalf f + o.loadHalf g) := by
  obtain ⟨L,l,lf⟩ := fourth i
  obtain ⟨N,n,ng⟩ := fourth o
  refine ⟨8*(L+N),by positivity,?_⟩
  intro f g cf cg
  have p := size_nonneg 1 f
  have q := size_nonneg 1 g
  have x := size_nonneg 4 f
  have y := size_nonneg 4 g
  have r := i.loadHalf_nonneg f
  have s := o.loadHalf_nonneg g
  have b := mul_le_mul (mul_le_mul (le_add_of_nonneg_right n)
    (le_add_of_nonneg_right y) x (add_nonneg l n)) (le_add_of_nonneg_right s) r
      (mul_nonneg (add_nonneg l n) (add_nonneg x y))
  have d := mul_le_mul (mul_le_mul (le_add_of_nonneg_left l)
    (le_add_of_nonneg_left x) y (add_nonneg l n)) (le_add_of_nonneg_left r) s
      (mul_nonneg (add_nonneg l n) (add_nonneg x y))
  unfold distance
  nlinarith only [mul_nonneg (add_nonneg p q) (sq_nonneg (size 1 f - size 1 g)),
    (lf f cf).trans b,(ng g cg).trans d]

def Slope (v : TraceVacuum l j A M G F) (H : Space → Space) (W : Set Space)
    (μ p q : ℝ) (i o : CurvedFace) (Ψ : Space ≃ₜ Space) (δ B : ℝ) :=
  ∀ {ρ σ γ : ℝ} {m : Paths} {I : Set ℝ}, Solution v H W μ p q ρ σ γ m I →
    IsCompact I → Convex ℝ I → UniqueDiffOn ℝ I → 0 ∈ I →
    ∀ t ∈ I, ∀ f g, FiniteLift.Regular f → FiniteLift.Regular g → distance f g ≤ δ →
    Graphs i o Ψ W f g (m.gap t) →
      (size 1 f + size 1 g)^3 ≤ B * distance f g * Evolution.motionEnergy v μ ρ σ m 0

include u in
theorem slope (pm : 0 ≤ μ) (pp : 0 ≤ p) (pq : 0 ≤ q) :
    ∃ δ > (0:ℝ), ∃ B ≥ (0:ℝ), Slope v H W μ p q i o Ψ δ B := by
  obtain ⟨δ,k,e⟩ := control u pm pp pq
  obtain ⟨N,l,b⟩ := steepness i o
  have pc := u.pos
  refine ⟨δ,k,4*N*C,by positivity,?_⟩
  intro ρ σ γ m I h ki c d z t ht f g cf cg a graph
  obtain ⟨F,hF,T,hT,w,_,r⟩ := e h ki c d z t ht f g cf cg a graph
  have y : F ≤ 4 * Evolution.motionEnergy v μ ρ σ m 0 := by
    linarith only [r,hT,weightedRow_nonneg i f,weightedRow_nonneg o g,
      Evolution.motion_nonneg v m t pm h.innerMass.le h.shellMass.le]
  have x := w.trans (mul_le_mul_of_nonneg_left y pc.le)
  exact (b f g cf cg).trans ((mul_le_mul_of_nonneg_left x (mul_nonneg l
    (add_nonneg (size_nonneg 4 f) (size_nonneg 4 g)))).trans_eq (by unfold distance; ring))

end Reduced
end Nonlinear
end WallPath
end GraphMetric
end Persist
end PlasmaLean.Circular.Construction.Flow
