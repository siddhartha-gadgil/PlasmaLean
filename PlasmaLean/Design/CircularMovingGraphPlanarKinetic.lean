/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphPlanarCurrentLocal

/-! # Cap-independent Maxwell bound for the physical six-species current -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Planar
open Fields MeasureTheory Set Filter Topology Real
open scoped RealInnerProductSpace ContDiff

open Bath.Burn.Rel Bath.Burn.Rel.Flight Bath.Burn.Rel.Flight.Species
open Bath.Burn.Rel.Kernel.Local.Reaction
open Bath.Burn.Rel.Mild
open Average (V)
open Metric
open scoped ENNReal
namespace Kinetic

variable {L C T A M e : ℝ} {g : Fin 6 → ℝ × ℝ → Space → ℝ}
    {E B : ℝ × ℝ → Space}

/-- Charged particle number plus kinetic energy in the local fiber. -/
def weight (y : Species.Momentum) := if y.1 = 5 then 0 else 1+cost y

def energy (L : ℝ) (g : Fin 6 → ℝ × ℝ → Space → ℝ) (E B : ℝ × ℝ → Space)
    (z : ℝ × ℝ) :=
  (‖E z‖^2 + ‖B z‖^2)/2 + ∫ y, cellsOf L g z y * weight y ∂Species.μ

def flux (L : ℝ) (g : Fin 6 → ℝ × ℝ → Space → ℝ) (E B : ℝ × ℝ → Space)
    (z : ℝ × ℝ) :=
  cross (E z) (B z) 2 + ∫ y, cellsOf L g z y * (velocity y 2 * weight y) ∂Species.μ

theorem plasma_energy (b : PhaseBox C g) :
    (plasma e L g E B).energy = energy L g E B := by
  funext z
  exact congrArg (_ + ·) (charged_test (cell_nonneg (fun i y => b.pos i z y) L)
    (fun y => 1+cost y))

theorem plasma_flux (b : PhaseBox C g) :
    (plasma e L g E B).flux = flux L g E B := by
  funext z
  refine congrArg (_ + ·) ((charged_test (cell_nonneg (fun i y => b.pos i z y) L)
    (fun y => velocity y 2 * (1+cost y))).trans ?_)
  apply integral_congr_ae
  filter_upwards with y
  by_cases h : y.1 = 5 <;> simp [weight,h,cellsOf]

def wave (e L : ℝ) (g : Fin 6 → ℝ × ℝ → Space → ℝ) (T σ : ℝ) (i : Fin 3)
    (R : ℝ → ℝ) :=
  LocallyIntegrable R volume ∧ WeakTransport T σ (fun z => readE (flow e L g z) i) R

def ceiling (e A M T : ℝ) := 3 * (‖charges e‖ * (2*A*T + M*T^2)) / 2

/-- The fields `E,B` in the energy law are the full planar fields. The
terminal observations `X,Y` are their driven parts. The bound is independent
of the momentum radius `L` and of the auxiliary phase ceiling `C`. -/
theorem field (pt : 0 ≤ T) (b : PhaseBox C g)
    (law : EnergyLaw T A M (energy L g E B) (flux L g E B))
    (neutral : ChargeLaw T (charge e L g) (fun z => readE (flow e L g z) 2))
    (X Y : ℝ → Space)
    (p1 : wave e L g T 1 0 (fun x => X x 0 + Y x 1))
    (m1 : wave e L g T (-1) 0 (fun x => X x 0 - Y x 1))
    (p2 : wave e L g T 1 1 (fun x => X x 1 - Y x 0))
    (m2 : wave e L g T (-1) 1 (fun x => X x 1 + Y x 0))
    (e3 : wave e L g T 0 2 (fun x => X x 2))
    (nb : ∀ᵐ x, Y x 2 = 0) :
    ∀ᵐ x, ‖X x‖ ≤ ceiling e A M T ∧ ‖Y x‖ ≤ ceiling e A M T := by
  let s := plasma e L g E B
  have law' : EnergyLaw T A M s.energy s.flux := by
    rw [plasma_energy b,plasma_flux b]
    exact law
  have l : ChargeLaw T s.charge (s.current 2) := by
    rw [plasma_charge b.pos,plasma_current b.pos]
    exact neutral
  have j : LocallyIntegrable (s.current 2) (slab T) := by
    rw [plasma_current b.pos]
    exact b.local_current e L T 2
  have w {σ : ℝ} {i : Fin 3} {R : ℝ → ℝ} (d : wave e L g T σ i R) :
      s.Wave T σ i R := by
    unfold Sources.Wave
    rw [plasma_current b.pos]
    exact d
  exact s.line pt (norm_nonneg _) (dispersion e L g E B) (charge_rate e)
    (((PiLp.continuous_apply 2 _ 2).comp velocity_cont).measurable)
    law' l j X Y (w p1) (w m1) (w p2) (w m2) (w e3) nb

end Kinetic
end PlasmaLean.Circular.Construction.Flow.Persist.Planar
