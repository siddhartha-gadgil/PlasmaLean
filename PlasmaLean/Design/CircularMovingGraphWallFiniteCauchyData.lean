/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphWallFiniteEvolutionData

/-! # The local Cauchy problem and its two-sided approximations -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Hyperbolic

open Fields Vacuum MeasureTheory Filter Metric Set Topology
open scoped ContDiff

abbrev Profile (ι : Type) := Space → ι → ℝ
abbrev Coeff (ι : Type) := Fin 3 → ι → ι → Space → (ι → ℝ) → ℝ

variable {ι : Type} [Fintype ι]

def D : List (Fin 3) → (Space → ℝ) → Space → ℝ
  | [], f => f
  | a :: w, f => fun x => fderiv ℝ (D w f) x (coordVec a)

/-- A smooth coefficient, localized in space on one fixed compact set. -/
structure Localized (A : Coeff ι) : Prop where
  smooth : ∀ a i j, ContDiff ℝ ∞ (Function.uncurry (A a i j))
  support : ∃ K : Set Space, IsCompact K ∧ ∀ a i j x, x ∉ K → ∀ z, A a i j x z = 0

structure Symmetric (A : Coeff ι) (ν : ι → (ι → ℝ) → ℝ) : Prop extends Localized A where
  metric : ∀ i, ContDiff ℝ ∞ (ν i)
  lower : ∃ c > (0:ℝ), ∀ i z, c ≤ ν i z
  symm : ∀ a i j x z, ν i z * A a i j x z = ν j z * A a j i x z

def centered (h : ℝ) (a : Fin 3) (f : Space → ℝ) (x : Space) :=
  (f (x + h • coordVec a) - f (x - h • coordVec a)) / (2*h)

def rhs (A : Coeff ι) (h : ℝ) (u : Profile ι) : Profile ι :=
  fun x i => ∑ a, ∑ j, A a i j x (u x) * centered h a (fun y => u y j) x

/-- Time marches out from zero in both directions. Only the uniform
bounds are restricted to the time window. -/
structure Grid (A : Coeff ι) (f : Profile ι) (T C h : ℝ) (u : ℤ → Profile ι) : Prop where
  initial : u 0 = f
  forward : ∀ k : ℤ, 0 ≤ k → ∀ x i,
    u (k+1) x i = u k x i + h^2 * rhs A h (u k) x i
  backward : ∀ k : ℤ, k ≤ 0 → ∀ x i,
    u (k-1) x i = u k x i - h^2 * rhs A h (u k) x i
  smooth : ∀ k, ContDiff ℝ ∞ (u k)
  rates : ∀ k, ContDiff ℝ ∞ (rhs A h (u k))
  bound : ∀ k : ℤ, |(k:ℝ)| * h^2 ≤ T → ∀ w : List (Fin 3), w.length ≤ 5 →
    ∀ i x, |D w (fun y => u k y i) x| ≤ C
  change : ∀ k : ℤ, |(k:ℝ)| * h^2 ≤ T → ∀ w : List (Fin 3), w.length ≤ 4 →
    ∀ i x, |D w (fun y => rhs A h (u k) y i) x| ≤ C

def Approximable (A : Coeff ι) (f : Profile ι) :=
  ∃ T > (0:ℝ), ∃ C > (0:ℝ), ∀ h ∈ Ioc (0:ℝ) 1, ∃ u, Grid A f T C h u

structure Solves (A : Coeff ι) (f : Profile ι) (T : ℝ) (u : ℝ → Profile ι) : Prop where
  initial : u 0 = f
  smooth : ∀ t, |t| < T → ∀ x, ContDiffAt ℝ 2 (Function.uncurry u) (t,x)
  system : ∀ t, |t| < T → ∀ x i,
    deriv (fun s => u s x i) t =
      ∑ a, ∑ j, A a i j x (u t x) * fderiv ℝ (fun y => u t y j) x (coordVec a)

def Solvable (A : Coeff ι) (f : Profile ι) :=
  ∃ T > (0:ℝ), ∃ u, Solves A f T u

end PlasmaLean.Circular.Construction.Flow.Persist.Hyperbolic
