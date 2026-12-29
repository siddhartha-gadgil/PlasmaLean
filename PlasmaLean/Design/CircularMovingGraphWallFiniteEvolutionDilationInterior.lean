/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphWallFiniteEvolutionDilationSolution
public import PlasmaLean.Design.CircularMovingGraphWallFiniteEvolutionInteriorLaunch
public import PlasmaLean.Design.CircularMovingGraphWallFiniteEvolutionInteriorRealize

/-! # Dilation preserves localized material solutions -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow
open Set Filter Topology Fields MeasureTheory Real
open PolynomialField Vacuum Design.RationalStellarator Real Rotation
open Harmonic Axis Control Forms Contract CircleEquation
open PlasmaLean.Circular.CoilControl.Newton

namespace Persist
open Metric

open PhaseData
open CoilControl CoilControl.SmoothBoundary
open Fields.QSRank
open scoped RealInnerProductSpace
namespace GraphMetric

open CurvedFace Frequency
open scoped ContDiff

namespace WallPath
namespace Nonlinear

namespace Evolution

open Material WallVacuum

variable {i o : CurvedFace} {Ψ : Space ≃ₜ Space}
    {U J D K W : Set Space} {l μ p q b C : ℝ} {j : Jet K 0}
    {A M G F : Map3} {H : Space → Space}
    {v : TraceVacuum l j A M G F} (u : WallData v H μ p q b i o U J D W Ψ C)
variable {ρ σ γ t s : ℝ} {I : Set ℝ} {Y : Space → Space}

variable {m : Paths}

namespace Interior

variable {P : ℝ → Space ≃ₜ Space} {Ω : Set Space} {B : Space → Space} {a : ℝ} {I' : Set ℝ}

theorem Patch.dilate (h : Patch Ω K P I) (a : ℝ)
    (inc : MapsTo (fun t => a*t) I' I) : Patch Ω K (Evolution.dilate a P) I' :=
  ⟨h.op,h.cp,h.sub,h.regular.dilate a,by rw [Evolution.dilate,mul_zero,h.start],
    fun _ ht => h.fixed _ (inc ht),fun _ ht => h.jac _ (inc ht)⟩

theorem Balance.dilate (h : Balance Ω B P μ p ρ γ (a*t)) (ha : a ≠ 0) :
    Balance Ω B (Evolution.dilate a P) μ p (ρ/a^2) γ t := by
  intro V c k s
  rw [spatialWork_dilate ha]
  exact h V c k s

theorem Cell.dilate (h : Cell D B P μ p ρ γ I) (ha : a ≠ 0)
    (inc : MapsTo (fun t => a*t) I' I) :
    Cell D B (Evolution.dilate a P) μ p (ρ/a^2) γ I' := by
  obtain ⟨_,_,sub,e,w⟩ := h
  exact ⟨_,_,sub,e.dilate a inc,fun _ ht => (w _ (inc ht)).dilate ha⟩

theorem coupled_dilate (a : ℝ) (P Q : ℝ → Space ≃ₜ Space) :
    (coupled P Q).dilate a = coupled (dilate a P) (dilate a Q) := rfl

include u in
/-- A motion confined to an interior core can leave the reference
density of the resting shell untouched. -/
theorem Cell.duration {T S : ℝ} (h : Cell (core v.R v.z) v.F P μ p ρ γ (Icc 0 T))
    (pt : 0 < T) (ps : 0 < S) (pr : 0 < ρ) (pw : 0 < σ) (pg : 1 < γ) :
    Solution v H W μ p q (ρ/(T/S)^2) σ γ (coupled (Evolution.dilate (T/S) P) rest.shell)
      (Icc 0 S) :=
  core_solution u (h.dilate (div_pos pt ps).ne' (mapsTo_duration pt ps))
    (uniqueDiffOn_Icc ps) (div_pos pr (sq_pos_of_ne_zero (div_pos pt ps).ne')) pw pg

theorem resting_energy (v : TraceVacuum l j A M G F) (P : ℝ → Space ≃ₜ Space)
    (μ ρ σ t : ℝ) :
    motionEnergy v μ ρ σ (coupled P rest.shell) t =
      kinetic (core v.R v.z) P μ ρ t := by
  simp [motionEnergy,kinetic,coupled,rest,Material.velocity]

theorem resting_energy_dilate (ha : a ≠ 0) (v : TraceVacuum l j A M G F)
    (P : ℝ → Space ≃ₜ Space) (μ ρ σ σ' t : ℝ) :
    motionEnergy v μ (ρ/a^2) σ' (coupled (dilate a P) rest.shell) t =
      motionEnergy v μ ρ σ (coupled P rest.shell) (a*t) := by
  rw [resting_energy,resting_energy,kinetic_dilate ha]

end Interior

end Evolution
end Nonlinear
end WallPath
end GraphMetric
end Persist
end PlasmaLean.Circular.Construction.Flow
