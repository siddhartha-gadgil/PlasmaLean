/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelMildReaction

/-! # The unclipped generator along the smoothed solution -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild
open Fields MeasureTheory Set Filter Topology

open Metric Real
open scoped NNReal


open scoped Interval


open MaxwellGroup Flight Flight.Species RelJump
open scoped ENNReal


variable {q : Fin 6 → ℝ} {T ρ M N P R δ : ℝ} {G : ℝ → Cell → Cell}
    (a : Source q T ρ M N P G)
    {rate : Fin 6 → ℝ → ℝ} (h : ∀ i, Measurable (rate i))

def atPoint (f : Total) (x : Space) : Cell := RelFiber.curry ENNReal.one_ne_top f x

def diffusion (rate : Fin 6 → ℝ → ℝ) (δ : ℝ) (f : Total) (x : Space)
    (y : Species.Momentum) :=
  AngleTest.operator (fun v => f (x,y.1,v)) y.2 (rate y.1 ‖y.2‖) δ

theorem Source.split (δ : ℝ) (t : ℝ) (x : Total) :
    a.gain h δ t x - (ρ+δ⁻¹) • x =
      (a.spatial t x - ρ • x) + (multi h δ).generator 1 δ x := by
  change a.spatial t x + δ⁻¹ • (multi h δ).mix 1 x - (ρ+δ⁻¹) • x =
    (a.spatial t x - ρ • x) + δ⁻¹ • ((multi h δ).mix 1 x - x)
  rw [add_smul,smul_sub]
  abel

def Source.net (δ t : ℝ) (x : Total) : Total := a.gain h δ t x - (ρ+δ⁻¹) • x

theorem Source.net_eq (δ t : ℝ) (f : Total) :
    ∀ᵐ x, ∀ᵐ y ∂Species.μ,
      a.net h δ t f (x,y) =
      G t (atPoint f x) y - ρ*(atPoint f x y) + diffusion rate δ f x y := by
  rw [Source.net,a.split]
  filter_upwards [RelFiber.lift_ae ENNReal.one_ne_top a.joint a.lip a.zero t f,
    RelFiber.curry_ae ENNReal.one_ne_top f,
    Measure.ae_ae_of_ae_prod (Lp.coeFn_add (a.spatial t f - ρ • f)
      ((multi h δ).generator 1 δ f)),
    Measure.ae_ae_of_ae_prod (Lp.coeFn_sub (a.spatial t f) (ρ • f)),
    Measure.ae_ae_of_ae_prod (Lp.coeFn_smul ρ f),
    Measure.ae_ae_of_ae_prod (multi_test h δ 1 f)] with x e c l d j w
  filter_upwards [e,c,l,d,j,w] with y f₁ f₂ f₃ f₄ f₅ f₆
  rw [f₃,Pi.add_apply,f₄,Pi.sub_apply,f₅,Pi.smul_apply,smul_eq_mul,f₆,atPoint,f₁,f₂]
  rfl

end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild
