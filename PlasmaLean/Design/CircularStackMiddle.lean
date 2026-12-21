/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularStackContinuation
public import PlasmaLean.Design.CircularStackSymmetry

/-! # The middle longitude detects the inner interface obstruction -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.CoilControl
open Set Filter Topology Fields MeasureTheory Real
open scoped ContDiff Interval

variable {Y₂ : Type*} [Zero Y₂]

/-- Traces for the shape variation (g,0). The second pressure row gives
the directional derivative of the outer potential, while the inner Neumann
condition gives the derivative of the weighted displacement. -/
structure MiddleTrace (Ω U : Set Space) (S₁ S₂ : AnglePoint → Space)
    (σ ν : ℝ) (row : Y₂ → AnglePoint → ℝ) (res : Y₂)
    (g : AnglePoint → ℝ) (pair : ℝ) where
  B : Space → Space
  variation : AnnularVariation Ω U S₂ B
  inner_mem : ∀ p, S₁ p ∈ closure Ω
  φ : AnglePoint → ℝ
  smooth : Differentiable ℝ φ
  first : ∀ x y, φ (x+2*π,y) = φ (x,y)
  second : ∀ x y, φ (x,y+2*π) = φ (x,y)
  trace : ∀ p w, fderiv ℝ φ p w = inner ℝ (B (S₂ p)) (fderiv ℝ S₂ p w)
  tangent : ∀ p, ∃ w, fderiv ℝ S₂ p w = B (S₂ p)
  pressure : ∀ p, inner ℝ (B (S₂ p)) (fderiv ℝ S₂ p (ν,1)) = row res p
  w : AnglePoint → ℝ
  ρ : AnglePoint → ℝ
  weight : ∀ p, w p = ρ p * g p
  pos : ∀ p, 0 < ρ p
  diff : Differentiable ℝ w
  pa : ∀ x y, w (x+2*π,y) = w (x,y)
  pu : ∀ x y, w (x,y+2*π) = w (x,y)
  normal : AnglePoint → Space
  neumann : ∀ p, fderiv ℝ w p (σ,1) = inner ℝ (B (S₁ p)) (normal p)
  v : AnglePoint → ℝ
  cv : ContDiff ℝ 1 v
  va : ∀ x y, v (x+2*π,y) = v (x,y)
  vu : ∀ x y, v (x,y+2*π) = v (x,y)
  longitude : (∫ x in (0:ℝ)..2*π, ∫ y in (0:ℝ)..2*π,
    w (x,y) * longitudeControl v (x,y) (σ,1)) = pair

theorem MiddleTrace.kill {Ω U : Set Space} {S₁ S₂ : AnglePoint → Space} {σ ν : ℝ}
    {row : Y₂ → AnglePoint → ℝ} {res : Y₂} {g : AnglePoint → ℝ} {pair : ℝ}
    (d : MiddleTrace Ω U S₁ S₂ σ ν row res g pair)
    (hi : Irrational σ) (ho : Irrational ν)
    (hz : row 0 = 0) (kernel : res = 0) (ann : pair = 0) : g = 0 := by
  have face : FaceData S₂ d.B ν d.φ :=
    ⟨d.smooth,d.first,d.second,d.trace,d.tangent,
      fun p => (d.pressure p).trans (by simp [kernel,hz])⟩
  have z := d.variation.unique (face.zero ho)
  have inv (p) : fderiv ℝ d.w p (σ,1) = 0 := by
    rw [d.neumann,z _ (d.inner_mem p),inner_zero_left]
  exact meridian_kills hi d.diff d.pa d.pu inv d.weight d.pos
    d.cv d.va d.vu (d.longitude.trans ann)

end PlasmaLean.Circular.CoilControl
