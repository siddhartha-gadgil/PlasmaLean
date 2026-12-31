/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedWallTouchChain

/-! # Quantitative conditions on the normal coordinate and the kinetic corrector -/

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

variable {u : Jet Kinetic.State} {T : Set Kinetic.State} {B n : ℝ}

/-- T is the part of the central strip with a positive normal
velocity moment. Bounds on derivatives need hold only in occupation. -/
structure Budget (D : Set Space) (y : SI.System W) (i : Fin 4)
    (ζ φ : Space → ℝ) (u : Jet Kinetic.State) (δ r B n : ℝ) (T : Set Kinetic.State) : Prop where
  one : 1 ≤ B
  smooth : ContDiff ℝ ∞ ζ
  chart : ContDiff ℝ ∞ φ
  unit : ∀ x, ζ x ∈ Icc (0:ℝ) 1
  speed : ∀ z, |normal i ζ z| ≤ B
  test : u ∈ tests y i
  value : ∀ z, |u.1 z - φ z.2.1| ≤ B * r
  center : ∀ z ∈ T, ζ z.2.1 = 1 ∧ |φ z.2.1| ≤ δ / 8
  active : ∀ᵐ z ∂occupied D y i 0 10,
    |u.2.1 z| ≤ B * r ∧
    (u.1 z - φ z.2.1) * normal i φ z ∈ Icc 0 (B * r) ∧
    (z ∈ T → n * r ≤ (u.1 z - φ z.2.1) * normal i φ z)

/-- A spatial cutoff and a kinetic corrector for one sign of approach. -/
def trace (φ ζ : Space → ℝ) (δ : ℝ) := tsupport ζ ∩ {x | |φ x| ≤ δ}

def risk (φ ζ : Space → ℝ) := tsupport ζ ∩ {x | 0 < φ x}

def price (B C : ℝ) := 4 * C * B ^ 2

def bonus (R n r δ : ℝ) := δ⁻¹ * (R * (n * r))

def debit (B C δ : ℝ) := price B C * δ

def extra (B C δ r : ℝ) := debit B C δ + δ⁻¹ * (C * (B * r))

def flag {X : Type*} (T : Set X) (x : X) := T.indicator (fun _ => (1:ℝ)) x

theorem flag_nonneg {X : Type*} (T : Set X) (x : X) : 0 ≤ flag T x :=
  indicator_nonneg (fun _ _ => zero_le_one) _

theorem flag_le {X : Type*} (T : Set X) (x : X) : flag T x ≤ 1 := by
  by_cases h : x ∈ T <;> simp [flag,h]

def bill (φ ζ : Space → ℝ) (B C δ r : ℝ) (x : Space) :=
  debit B C δ * flag (trace φ ζ δ) x + extra B C δ r * flag (risk φ ζ) x

structure Account (D : Set Space) (y : SI.System W) (i : Fin 4)
    (u : Jet Kinetic.State) (T : Set Kinetic.State) (V U : Set Space) (a b c : ℝ) : Prop where
  mem : u ∈ tests y i
  cost : ∀ z, |u.1 z| ≤ b * flag V z.2.1 + c * flag U z.2.1
  earn : ∀ᵐ z ∂occupied D y i 0 10,
    a * flag T z ≤ u.2.1 z + (b * flag V z.2.1 + c * flag U z.2.1)

end Touch
end WallDiffusion
end Matched.Resolved
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
