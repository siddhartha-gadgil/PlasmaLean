/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedSeed
public import PlasmaLean.Design.CircularMovingGraphRelJumpSpecies

/-! # The four angular sectors and their finite rotation projections -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
open Fields MeasureTheory Set Filter Topology Metric
open Bath.Burn Bath.Burn.Rel
open scoped NNReal ENNReal ContDiff RealInnerProductSpace

open Layer
namespace Matched

open Flight.Species Kernel
open RelJump
open scoped Classical
namespace Resolved.Angular

open Bath (Turn turn angularFactor angularStep turnLinear)


/-- The scheme distinguishes the diagonal and off-diagonal parts of the
second spherical harmonics at finite angular step. -/
inductive Mode where
  | scalar
  | dipole
  | diagonal
  | mixed
  deriving DecidableEq, Fintype

def average (θ : ℝ) (f : Space → ℝ) (p : Space) :=
  (∑ k : Turn, f (Bath.turn θ k p))/6

def eigen (θ : ℝ) : Mode → ℝ
  | .scalar => 1
  | .dipole => angularFactor θ
  | .diagonal => Real.cos θ ^ 2
  | .mixed => (2*Real.cos θ + Real.cos (2*θ))/3

def parity : Mode → ℝ
  | .dipole => -1
  | _ => 1

structure Pure (k : Mode) (f : Space → ℝ) : Prop where
  even_odd : ∀ p, f (-p) = parity k*f p
  eigenvalue : ∀ θ p, average θ f p = eigen θ k*f p

/- The projectors only use the antipodal map and rotations at two fixed
angles. Thus they preserve smoothness even at zero momentum and at the
vacuum edge where the radial scale vanishes. -/
def odd (f : Space → ℝ) (p : Space) := (f p-f (-p))/2

def cross (f : Space → ℝ) (p : Space) :=
  3/4*(f p-average Real.pi f p)-odd f p

def mean (f : Space → ℝ) (p : Space) :=
  average (Real.pi/2) f p + (cross f p-odd f p)/3

def part (k : Mode) (f : Space → ℝ) (p : Space) :=
  match k with
  | .scalar => mean f p
  | .dipole => odd f p
  | .diagonal => f p - mean f p - odd f p - cross f p
  | .mixed => cross f p

def Split (f : Space → ℝ) := ∀ k, Pure k (part k f)

theorem sum_four {M : Type*} [AddCommMonoid M] (f : Mode → M) :
    ∑ k : Mode, f k = f .scalar + f .dipole + f .diagonal + f .mixed := by
  have h : (Finset.univ : Finset Mode) = {.scalar,.dipole,.diagonal,.mixed} := by
    ext k
    cases k <;> simp
  rw [h]
  simp [add_assoc]

theorem assemble (f : Space → ℝ) (p : Space) :
    ∑ k, part k f p = f p := by
  rw [sum_four]
  simp only [part]
  ring

variable {f g : Space → ℝ} {k : Mode}

theorem Pure.project (h : Pure k f) (j : Mode) :
    part j f = if j = k then f else 0 := by
  funext p
  cases k <;> cases j <;>
    simp [part,mean,cross,odd,h.eigenvalue,h.even_odd,eigen,parity,angularFactor,
      Real.cos_two_mul] <;> ring

theorem pure_zero (k : Mode) : Pure k 0 := by
  constructor
  · simp
  simp [average]

theorem Pure.split (h : Pure k f) : Split f := by
  intro i
  rw [h.project]
  split
  · subst i
    exact h
  exact pure_zero _

end Resolved.Angular

end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
