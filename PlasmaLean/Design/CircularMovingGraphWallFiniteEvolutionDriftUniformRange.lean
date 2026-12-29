/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphWallFiniteEvolutionDriftUniformCost

/-! # Uniform two-sided bounds for the kinetic energy -/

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

open Material WallVacuum Interior
namespace Drift

open Stress

variable {τ b : ℝ} (w : Device τ b) {ρ σ γ ε a S T : ℝ} {φ : Space → ℝ}
    {P : ℝ → Space ≃ₜ Space}

def fixedMass (ρ σ : ℝ) :=
  volume.real (core w.v.R w.v.z) * (pulsePermeability*ρ) +
  volume.real (core w.v.S w.v.w \ core w.v.R w.v.z) * (pulsePermeability*σ)

def floor (ρ : ℝ) (c : Space) :=
  volume.real (core w.v.R w.v.z) * (pulsePermeability*ρ) * ‖c‖^2

theorem kinetic_range {c : Space} (pr : 0 < ρ) (ps : 0 < σ)
    (k : 0 < T) (d : Cut φ (core w.v.R w.v.z) (core w.v.S w.v.w))
    (h : ∀ t ∈ Icc 0 T, Slice φ c P t) (nc : c ≠ 0) {r : ℝ}
    (a : RestBound (core w.v.R w.v.z) w.v.G P (Icc 0 T) r) :
    0 < floor w ρ c ∧ ∀ t ∈ Icc 0 T,
      Evolution.motionEnergy w.v pulsePermeability ρ σ (paths P) t ∈
        Icc (floor w ρ c) (fixedMass w ρ σ * r^2) := by
  have j := left_mem_Icc.mpr k.le
  have m := pulsePermeability_pos
  have y (t) (ht : t ∈ Icc 0 T) :
      kinetic (core w.v.R w.v.z) P pulsePermeability ρ t = floor w ρ c :=
    core_energy k d h ht w.v.dom.oi.measurableSet _ _
  refine ⟨?_,?_⟩
  · rw [← y 0 j]
    apply kinetic_pos (h 0 j).regular w.v.dom.ci w.v.dom.oi m pr w.wall.pressure.2.1
    rwa [constant_speed k d h j w.wall.pressure.2.1]
  intro t ht
  have z := (h t ht).regular
  constructor
  · exact (y _ ht).symm.trans_le
      (le_add_of_nonneg_right (kinetic_nonneg P _ m.le ps.le t))
  rw [fixedMass,add_mul]
  exact add_le_add (kinetic_cap z w.v.dom.ci m pr (a.speed t ht))
    (kinetic_cap z (middle_side w.wall).cp m ps (a.speed t ht))

theorem small_cap (A : ℝ) (p : 0 < ε) :
    ∃ η ∈ Ioc 0 ε, A * η^2 < ε := by
  have c : Continuous (fun t : ℝ => A*t^2) := by fun_prop
  have e : A*0^2 < ε := by simpa using p
  have g : ∀ᶠ r in 𝓝[>] (0:ℝ), r ∈ Ioc 0 ε ∧ A*r^2 < ε :=
    (eventually_mem_nhdsWithin.and (mem_nhdsWithin_of_mem_nhds (ge_mem_nhds p))).and
      (mem_nhdsWithin_of_mem_nhds ((c.tendsto 0) (gt_mem_nhds e)))
  exact g.exists

end Drift
end Evolution
end Nonlinear
end WallPath
end GraphMetric
end Persist
end PlasmaLean.Circular.Construction.Flow
