/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelColumnTimeMoment

/-! # Scalar testing of the six coupled planar equations -/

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

variable {h : Space → ℝ}

theorem probe_place (i : Fin 6) (c : ContDiff ℝ ∞ h) (k : HasCompactSupport h) :
    Kinetic.Probe (place i h) := by
  intro j
  by_cases e : j = i
  · simpa only [place,ite_eq_left e] using And.intro c k
  simp only [place,ite_eq_right e]
  exact ⟨contDiff_const,HasCompactSupport.zero⟩

theorem mul_place (i : Fin 6) (h : Space → ℝ) (f : Species.Momentum → ℝ) :
    (fun y => f y * place i h y) = place i (fun x => f (i,x) * h x) := by
  funext ⟨j,x⟩
  by_cases e : j = i
  · subst j
    simp [place]
  simp [place,e]

theorem test_place (i : Fin 6) (h : Space → ℝ) (u : Cell) :
    integralTest (place i h) u = ∫ p, u (i,p) * h p := by
  rw [integralTest,mul_place,place_integral]

theorem source_place (d : Calibrated) (P : Parameters) (i : Fin 6) (h : Space → ℝ)
    (u : Cell) :
    Kinetic.sourceMoment d P (place i h) u =
      ∫ p, Transfer.rawLaw d P u (i,p) * h p := by
  rw [Kinetic.sourceMoment,mul_place,place_integral]

def force (e : ℝ) (E B : Space) (i : Fin 6) (p : Space) :=
  charges e i • (E + cross (Average.V (masses i) p) B)

def momentumAction (e : ℝ) (E B : Space) (ν : Fin 6 → Space → ℝ)
    (i : Fin 6) (h : Space → ℝ) (p : Space) :=
  fderiv ℝ h p (force e E B i p) + ν i p * AngleTest.lap h p

theorem action_place (e : ℝ) (E B : Space) (ν : Fin 6 → Space → ℝ)
    (i : Fin 6) (h : Space → ℝ) :
    Kinetic.action e E B ν (place i h) = place i (momentumAction e E B ν i h) := by
  funext ⟨j,p⟩
  by_cases w : j = i
  · subst j
    simp [Kinetic.action,Kinetic.velocity,place,momentumAction,force]
  simp [Kinetic.action,place,w,AngleTest.lap,AngleTest.curve,Function.comp_def]

def density (L : ℝ) (g : Fin 6 → ℝ × ℝ → Space → ℝ) (i : Fin 6)
    (z : ℝ × ℝ) (p : Space) :=
  (closedBall (0:Space) L).indicator (g i z) p

theorem density_meas (b : Kinetic.PhaseBox C g) (i : Fin 6) (L : ℝ) :
    Measurable (Function.uncurry (density L g i)) :=
  (b i).1.indicator (measurableSet_closedBall.preimage measurable_snd)

theorem density_slot (b : Kinetic.PhaseBox C g) (i : Fin 6) (L : ℝ) (z : ℝ × ℝ) :
    (fun p => cellsOf L g z (i,p)) =ᵐ[volume] density L g i z := by
  filter_upwards [species_ae (b.data z L) i] with p h
  simp [h,crop,allSlots,density,indicator]

theorem pair_density (b : Kinetic.PhaseBox C g) (i : Fin 6) (L : ℝ) (z : ℝ × ℝ)
    (h : Space → ℝ) :
    integralTest (place i h) (cellsOf L g z) = ∫ p, density L g i z p * h p := by
  rw [test_place]
  exact integral_congr_ae ((density_slot b i L z).mono fun _ e => congrArg (· * _) e)

end Change

end Column

end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild
