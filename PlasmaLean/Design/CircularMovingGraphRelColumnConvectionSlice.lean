/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelColumnConvectionSplit
public import PlasmaLean.Design.CircularMovingGraphRelColumnAverageTrace

/-! # The momentum slice of the smoothed kinetic equation -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild
open Fields MeasureTheory Set Filter Topology

open Metric Real
open scoped NNReal
open scoped Interval
open MaxwellGroup Flight Flight.Species
open scoped ENNReal

namespace Column

open Metric
open scoped RealInnerProductSpace ContDiff
open Rel.Kernel Rel.Kernel.Local

open Kernel.Local.Reaction Planar

namespace Change

variable {T e L C D : ℝ} {P : Parameters} {d : Calibrated}
    {ν : Fin 6 → Space → ℝ} {E B : ℝ × ℝ → Space} {u₀ : ℝ → Cell}
    {g : Fin 6 → ℝ × ℝ → Space → ℝ} {f : Species.Momentum → ℝ} {ψ : ℝ → ℝ}

variable {a b : ℝ}

variable {Q : Fin 6 → ℝ × ℝ → Space → ℝ} {N : Space → ℝ} {x : Y}

def angularPair (F k : Y → ℝ) (N : Space → ℝ) (x y : Y) :=
  weightedPhase N F y * angular (fun z => k (z-y)) x

def lineField (e : ℝ) (E B : ℝ × ℝ → Space) (i : Fin 6) (t : ℝ) :=
  velocityField e (fun z => E (t,z)) (fun z => B (t,z)) i

theorem speed_test (c : Kinetic.PhaseBox C g) (L : ℝ) (i : Fin 6) (z : ℝ × ℝ)
    (h : Space → ℝ) (s : Continuous h) (k : HasCompactSupport h) :
    Integrable (fun p => density L g i z p * (Average.V (masses i) p 2 * h p)) := by
  have m : Continuous (fun p => Average.V (masses i) p 2) :=
    (PiLp.continuous_apply 2 _ 2).comp (Average.V_smooth (masses_pos i)).continuous
  exact ((m.mul s).integrable_of_hasCompactSupport k.mul_left).bdd_mul
    (density_meas c i L).of_uncurry_left.aestronglyMeasurable
    (ae_of_all _ (density_bound c i L z))

theorem split_slice (c : Kinetic.PhaseBox C g) (pb : 0 < b) (l : 2*b ≤ ‖x.2‖)
    (t z : ℝ) (i : Fin 6) (eq : ∀ q, b ≤ ‖q‖ → N q = ν i q)
    (src : ∀ᵐ p, Q i (t,z) p = Transfer.rawLaw d P (cellsOf L g (t,z)) (i,p)) :
    let F := slice (density L g i) t
    let V := lineField e E B i t
    let G := angularPair F (rectangle a b) N x
    let A := flowPair F (rectangle a b) V x
    Integrable (fun p => G (z,p) - A (z,p)) →
    drift e L d P ν E B g (place i (atCenter b x.2)) (atCenter a x.1) (t,z) =
    (∫ p, G (z,p) - A (z,p)) +
      (∫ p, Q i (t,z) p * atCenter b x.2 p) * atCenter a x.1 z := by
  intro F V G A j
  let H (p : Space) := F (z,p) * (Average.V (masses i) p 2 * atCenter b x.2 p)
  let a₁ := deriv (atCenter a x.1) z
  let a₂ := atCenter a x.1 z
  let K (p : Space) := F (z,p) *
    momentumAction e (E (t,z)) (B (t,z)) ν i (atCenter b x.2) p
  have u : Integrable H := speed_test c L i (t,z) _ (center_smooth _ _).continuous
    (center_compact pb _)
  have id (p : Space) : K p * a₂ = (G (z,p) - A (z,p)) - H p * a₁ := by
    have r := action_split (N:=N) pb l e (fun u => E (t,u)) (fun u => B (t,u)) i eq a (z,p)
    apply_fun (F (z,p) * ·) at r
    simp only [H,K,a₁,a₂,G,A,V,angularPair,weightedPhase,flowPair,lineField] at r ⊢
    linear_combination r
  have v : (∫ p, K p) * a₂ = (∫ p, G (z,p) - A (z,p)) - (∫ p, H p) * a₁ := by
    rw [← integral_mul_const,← integral_mul_const,← integral_sub j (u.mul_const _)]
    exact integral_congr_ae (ae_of_all _ id)
  have d₁ := integral_congr_ae (src.mono (fun p h => congrArg (· * atCenter b x.2 p) h))
  unfold drift
  dsimp only
  rw [mul_place,action_place,pair_density c,pair_density c,source_place,← d₁]
  change (∫ p, H p) * a₁ + ((∫ p, K p) + _) * a₂ = _
  rw [add_mul,v]
  unfold a₂
  ring

end Change

end Column

end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild
