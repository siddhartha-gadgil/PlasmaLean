/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphWallFiniteEvolutionInteriorVelocity

/-! # Consequences of realizing a compact interior pulse on one device -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow
open Set Filter Topology Fields MeasureTheory Real
open scoped Interval
open PolynomialField Vacuum Design.RationalStellarator Real Rotation
open Harmonic Axis Control Forms Contract CircleEquation
open PlasmaLean.Circular.CoilControl.Newton

namespace Persist.GraphMetric
open Metric PhaseData CoilControl CoilControl.SmoothBoundary
open Fields.QSRank
open scoped RealInnerProductSpace ContDiff
open CurvedFace Frequency
namespace WallPath.Nonlinear

namespace Evolution

open Material WallVacuum

variable {i o : CurvedFace} {Ψ : Space ≃ₜ Space}
    {U J D K W : Set Space} {l μ p q b C : ℝ} {j : Jet K 0}
    {A M G F : Map3} {H : Space → Space}
    {v : TraceVacuum l j A M G F} (u : WallData v H μ p q b i o U J D W Ψ C)
variable {ρ σ γ t s : ℝ} {I : Set ℝ} {Y : Space → Space}



namespace Interior

variable {P : ℝ → Space ≃ₜ Space}

theorem initial_energy (v : TraceVacuum l j A M G F) (P : ℝ → Space ≃ₜ Space)
    (μ ρ σ : ℝ) :
    motionEnergy v μ ρ σ (coupled P rest.shell) 0 =
      cost (core v.R v.z) μ ρ (Material.velocity P 0) := by
  simp [motionEnergy,kinetic,coupled,rest,Material.velocity,cost]

include u

/-- A quantitative reduction to one local Cauchy problem. The data are
constructed here. Realization of the data by an interior solution is
a separate hypothesis. At positive small times both the particle
position and the relative density must have changed. -/
theorem pulse_data (pm : 0 < μ) (pr : 0 < ρ) (ps : 0 < σ) (pg : 1 < γ)
    {ε : ℝ} (pe : 0 < ε) :
    ∃ V : Space → Space, ContDiff ℝ ∞ V ∧ HasCompactSupport V ∧
      tsupport V ⊆ core v.R v.z ∧ V (circle 0) ≠ 0 ∧ fieldDiv V (circle 0) ≠ 0 ∧
      cost (core v.R v.z) μ ρ V < ε ∧
      ∀ {T : ℝ} {P : ℝ → Space ≃ₜ Space}, 0 < T →
        Cell (core v.R v.z) v.F P μ p ρ γ (Icc 0 T) → Material.velocity P 0 = V →
        Solution v H W μ p q ρ σ γ (coupled P rest.shell) (Icc 0 T) ∧
        motionEnergy v μ ρ σ (coupled P rest.shell) 0 ∈ Ioo 0 ε ∧
        ∀ᶠ t in 𝓝[>] (0:ℝ), t ∈ Icc 0 T ∧ P t (circle 0) ∈ core v.R v.z ∧
          t * (‖V (circle 0)‖ / 2) < ‖P t (circle 0) - circle 0‖ ∧
          density (P t) (P t (circle 0)) ≠ 1 := by
  have x := u.pressure.2.1
  obtain ⟨V,c,k,s,a,d,e⟩ := small_pulse v.dom.oi x μ ρ pe
  refine ⟨V,c,k,s,a,d,e,?_⟩
  intro T P pt h w
  rw [← w] at a d
  refine ⟨core_solution u h (uniqueDiffOn_Icc pt) pr ps pg,?_,?_⟩
  · rw [initial_energy]
    exact ⟨kinetic_pos h.regular v.dom.ci v.dom.oi pm pr x a,by rw [w]; exact e⟩
  have m := moves h.regular h.launch a
  have n := density_changes h.regular h.launch d
  rw [w] at m
  filter_upwards [m.filter_mono (nhdsGT_le_nhdsNE _),n.filter_mono (nhdsGT_le_nhdsNE _),
    self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (gt_mem_nhds pt)] with t u v' p q
  have y : 0 < t := p
  have l : t ∈ Icc 0 T := ⟨y.le,le_of_lt q⟩
  exact ⟨l,(h.image l) ▸ mem_image_of_mem _ x,by rwa [abs_of_pos y] at u,v'⟩

end Interior

end Evolution

end WallPath.Nonlinear
end Persist.GraphMetric
end PlasmaLean.Circular.Construction.Flow
