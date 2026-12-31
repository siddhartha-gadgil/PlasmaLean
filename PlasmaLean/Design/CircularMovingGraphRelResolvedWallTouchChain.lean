/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedWallTouchBendCost

/-! # A localized kinetic test with convex normal drift -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
open Fields MeasureTheory Set Filter Topology Metric
open Bath.Burn Bath.Burn.Rel
open scoped NNReal ENNReal ContDiff RealInnerProductSpace
open Layer Flight.Species Kernel
namespace Matched.Resolved

open Rel.Mild Mild.Pulse Spatial Cuts MaxwellGroup
open scoped Interval
namespace WallDiffusion
open Gross.Tree.Kinetic
open Gross Gross.Tree Transition
open Orbit.Magnetic
open Rel.Collision (H H_pos H_sq H_lipschitz timelike)

variable {W D : Set Space} {y : SI.System W} {i : Fin 4}
    {m r α M P : ℝ} {p q x : Space} {χ : Space → ℝ}

open WallBirth Bath.Burn.Retain
variable {d l : ℝ} {S : Set Space}


variable {Q E : Measure Book} {K β N : ℝ} {A U : Set Space}

variable {G : Set Book}

namespace Touch
variable {δ σ η C R : ℝ} {φ ζ : Space → ℝ} {z : Kinetic.State} {V : Set Space}

variable {u : Jet Kinetic.State}

def level (φ : Space → ℝ) (δ : ℝ) (x : Space) := δ⁻¹ * φ x

def layer (y : SI.System W) (i : Fin 4) (φ : Space → ℝ) (δ : ℝ)
    (u : Jet Kinetic.State) :=
  δ • scalar i (bend ∘ level φ δ) + Jet.product (frequency y i)
    (scalar i (deriv bend ∘ level φ δ)) (u - scalar i φ)

def sensor (y : SI.System W) (i : Fin 4) (ζ φ : Space → ℝ) (δ : ℝ)
    (u : Jet Kinetic.State) :=
  Jet.product (frequency y i) (scalar i ζ) (layer y i φ δ u)

theorem sensor_mem (a : ContDiff ℝ ∞ ζ) (b : ContDiff ℝ ∞ φ)
    (h : u ∈ tests y i) (δ : ℝ) : sensor y i ζ φ δ u ∈ tests y i := by
  have c : ContDiff ℝ ∞ (level φ δ) := contDiff_const.mul b
  exact (Kinetic.closed y i).mul _ (scalar_mem _ _ a) _ ((tests y i).add_mem
    ((tests y i).smul_mem _ (scalar_mem _ _ (bend_smooth.comp c)))
    ((Kinetic.closed y i).mul _ (scalar_mem _ _ (bend_slope.comp c))
      _ ((tests y i).sub_mem h (scalar_mem _ _ b))))

theorem chain {f : ℝ → ℝ} (s : ContDiff ℝ ∞ φ) (t : ContDiff ℝ ∞ f)
    (δ : ℝ) (x v : Space) :
    fderiv ℝ (f ∘ level φ δ) x v = deriv f (level φ δ x) * (δ⁻¹ * fderiv ℝ φ x v) := by
  have a : HasFDerivAt (level φ δ) (δ⁻¹ • fderiv ℝ φ x) x :=
    ((s.differentiable (by simp) x).hasFDerivAt).const_smul δ⁻¹
  rw [((t.differentiable (by simp) _).hasDerivAt.comp_hasFDerivAt x a).fderiv]
  rfl

def normal (i : Fin 4) (φ : Space → ℝ) (z : Kinetic.State) :=
  fderiv ℝ φ z.2.1 (SI.speed i z.2.2)

theorem layer_drift (b : ContDiff ℝ ∞ φ) (p : 0 < δ)
    (y : SI.System W) (i : Fin 4) (u : Jet Kinetic.State) (z : Kinetic.State) :
    (layer y i φ δ u).2.1 z =
      deriv bend (level φ δ z.2.1) * u.2.1 z +
      δ⁻¹ * deriv (deriv bend) (level φ δ z.2.1) *
        ((u.1 z - φ z.2.1) * normal i φ z) := by
  change δ * fderiv ℝ (bend ∘ level φ δ) z.2.1 (SI.speed i z.2.2) +
    (Jet.product (frequency y i) (scalar i (deriv bend ∘ level φ δ))
      (u - scalar i φ)).2.1 z = _
  simp only [Jet.product, Jet.bracket, scalar, Prod.snd_sub, Prod.fst_sub, Pi.sub_apply,
    Pi.zero_apply, zero_mul, Finset.sum_const_zero, mul_zero, Function.comp_apply,
    chain b bend_smooth, chain b bend_slope, normal]
  field_simp
  ring

theorem layer_value (y : SI.System W) (i : Fin 4) (φ : Space → ℝ) (δ : ℝ)
    (u : Jet Kinetic.State) (z : Kinetic.State) :
    (layer y i φ δ u).1 z = δ * bend (level φ δ z.2.1) +
      deriv bend (level φ δ z.2.1) * (u.1 z - φ z.2.1) := rfl

theorem sensor_value (y : SI.System W) (i : Fin 4) (ζ φ : Space → ℝ) (δ : ℝ)
    (u : Jet Kinetic.State) (z : Kinetic.State) :
    (sensor y i ζ φ δ u).1 z = ζ z.2.1 * (layer y i φ δ u).1 z := rfl

theorem sensor_drift (y : SI.System W) (i : Fin 4) (ζ φ : Space → ℝ) (δ : ℝ)
    (u : Jet Kinetic.State) (z : Kinetic.State) :
    (sensor y i ζ φ δ u).2.1 z = ζ z.2.1 * (layer y i φ δ u).2.1 z +
      (layer y i φ δ u).1 z * normal i ζ z := by
  simp [sensor, Jet.product, Jet.bracket, scalar, normal]

end Touch
end WallDiffusion
end Matched.Resolved
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
