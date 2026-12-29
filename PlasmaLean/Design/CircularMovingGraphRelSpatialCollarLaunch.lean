/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialCollarDensity

/-! # Agreement of launch energy under the permitted moment constraints -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
open Bath.Burn Bath.Burn.Rel Rel.Mild CoilControl
open Rel.Kernel.Local.Reaction (Parameters)
open Rel.Transfer (Sensors)
open Fields MeasureTheory Set Filter Topology Metric Flight Flight.Species
open Pulse Cuts PhaseData
open Burn.Operating hiding I Layer SpatialLedger SpatialErrors
open Spatial Stress Forms Contract Design.RationalStellarator PolynomialField
open Rel.Kernel Vacuum Bath.Burn.Retain MeteredRun
open scoped NNReal RealInnerProductSpace
open MaxwellGroup Column

namespace CollarEnergy

open Rel.Transfer

/-- Counts and kinetic moments suffice, even for distinct launch densities. -/
def readings (u : Cell) : ℝ :=
  (∑ i, ∫ p, u (i,p) * shellK (masses i) p) + ∑ i, rawCount u i * masses i

theorem energy_eq {u : Cell}
    (hu : Integrable (fun y => u y * Collision.H (masses y.1) y.2) Species.μ) :
    energy u = readings u := by
  have m : Measurable (fun y : Species.Momentum => masses y.1) :=
    (measurable_of_finite _).comp measurable_fst
  have i := (L1.integrable_coeFn u).mul_bdd m.aestronglyMeasurable
    (c:=‖masses‖) (ae_of_all _ fun y => norm_le_pi_norm _ y.1)
  have k : Integrable (fun y => u y * shellK (masses y.1) y.2) Species.μ := by
    simp only [shellK,mul_sub]
    exact hu.sub i
  have e : (fun y => u y * Collision.H (masses y.1) y.2) =
      fun y => u y * shellK (masses y.1) y.2 + u y * masses y.1 := by
    ext y
    simp [shellK,Collision.H,mul_sub]
  unfold energy readings
  rw [e,integral_add k i,integral_prod _ k,integral_prod _ i,integral_count,integral_count]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  change (∫ y, u (i,y) * masses i) = _
  rw [integral_mul_const,rawCount]

theorem readings_eq {u v : Cell} (h : Perturb.Same u v) :
    readings u = readings v := by simp only [readings,h.kinetic,h.count]

variable {τ b c ε tol : ℝ} {d : Device τ b}
    {x : Zone d.a c 1} {y : Zone d.a c 0.9} {P : Parameters}
    {P₀ R N Q L C Λ : ℝ} {s : Sensors} {α : Fin 6 → ℝ}
    (r : MeteredRun d.v d.H x y ε P P₀ R N Q L s (fun i z => α i/z^3) d.W C Λ tol)

variable {L' C' : ℝ} {s' : Sensors} {β : Fin 6 → ℝ}
    (q : MeteredRun d.v d.H x y ε P P₀ R N Q L' s' (fun i z => β i/z^3) d.W C' Λ)

theorem initial_wave : wave r 0 = wave q 0 := by
  simp only [wave, MaxwellGroup.initial]
  apply Lp.ext
  filter_upwards [(r.run.run 0).nominal.2.2.1,(q.run.run 0).nominal.2.2.1] with z a b
  exact a.trans b.symm

theorem initial_cost : cost r 0 =ᵐ[volume] cost q 0 := by
  have i := (Every.particle_finite r.traces 0).1
  have j := (Every.particle_finite q.traces 0).1
  filter_upwards [r.clear.initial,q.clear.initial] with z a b
  simp only [cost,density,initial_wave r q,energy_eq (i z),energy_eq (j z)]
  by_cases e : Dilation.back Λ z ∈ core d.v.R d.v.z
  · rw [readings_eq (a.first e),readings_eq (b.first e)]
  by_cases o : Dilation.back Λ z ∈ core d.v.S d.v.w
  · rw [readings_eq (a.second o e),readings_eq (b.second o e)]
  rw [a.outside o,b.outside o]

end CollarEnergy
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
