/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelMildNet

/-! # Removal of the fuel truncation on every time slice -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild
open Fields MeasureTheory Set Filter Topology

open Metric Real
open scoped NNReal


open scoped Interval


open MaxwellGroup Flight Flight.Species RelJump
open scoped ENNReal


open Kernel.Local.Reaction

variable (b : Parameters) (θ : Activation 1)
    {G : ℝ → Cell → Cell} {σ : ℝ} {w : Cell}

def combined (G : ℝ → Cell → Cell) (t : ℝ) (w : Cell) := reaction b θ t w + G t w

def actual (σ : ℝ) (G : ℝ → Cell → Cell) (t : ℝ) (w : Cell)
    (y : Species.Momentum) :=
  θ.value t w * Kernel.Local.Reaction.physical b
    (fun p => w (0,p)) (fun p => w (1,p)) y + (G t w y - σ*w y)

theorem combined_eq (σ : ℝ) (a : Ceiling fuels b.A w) (G : ℝ → Cell → Cell) (t : ℝ) :
    ∀ᵐ y ∂Species.μ, combined b θ G t w y - (b.loss+σ)*w y = actual b θ σ G t w y := by
  filter_upwards [Lp.coeFn_add (reaction b θ t w) (G t w),reaction_exact b θ a le_rfl t]
    with y i j
  rw [combined,i,Pi.add_apply,j,actual]
  ring

variable {m : Fin 6 → ℝ} {pm : ∀ i, 0 < m i} {T e N P R δ : ℝ}
    {k : MaxwellGroup.Kernel} {p : 0 ≤ T} {D : Field} {x₀ : Total}
    {u₀ : MaxwellGroup.State} {u : History T} {f : ℝ → Total}
    {a : Source (charges e) T (b.loss+σ) b.A N P (combined b θ G)}
    {rate : Fin 6 → ℝ → ℝ} {h : ∀ i, Measurable (rate i)}

theorem Pulse.physical (v : Pulse a h m pm k p D δ R x₀ u₀ u f) (t : ℝ) (ht : t ∈ Icc 0 T) :
    ∀ᵐ x, ∀ᵐ y ∂Species.μ,
      a.net h δ t (f t) (x,y) =
      actual b θ σ G t (atPoint (f t) x) y + diffusion rate δ (f t) x y := by
  filter_upwards [(v.fuel t ht).fiber,a.net_eq h δ t (f t)] with x i j
  filter_upwards [j,combined_eq b θ σ i G t] with y d l
  rw [d,atPoint,l]

end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild
