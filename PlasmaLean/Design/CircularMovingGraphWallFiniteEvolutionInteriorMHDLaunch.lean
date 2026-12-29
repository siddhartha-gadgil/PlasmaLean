/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphWallFiniteEvolutionInteriorMHDPulse

public import PlasmaLean.Design.CircularMovingGraphWallFiniteEvolutionDilationLaunch

/-! # Local motion and finite-duration pulses from one Cauchy problem -/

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

open Hyperbolic

variable {x : Space} {ε : ℝ}

/-- A local pulse at the original reference density. For any other
duration, the pulse family uses its stated change in core mass. -/
def MovingPulse (v : TraceVacuum l j A M G F) (H : Space → Space) (W : Set Space)
    (μ p q ρ γ : ℝ) (x : Space) (ε : ℝ) (V : Space → Space) :=
  ∃ T > (0:ℝ), ∃ P : ℝ → Space ≃ₜ Space, Material.velocity P 0 = V ∧
    Cell (core v.R v.z) v.F P μ p ρ γ (Icc 0 T) ∧
    (∀ σ > 0, Solution v H W μ p q ρ σ γ (coupled P rest.shell) (Icc 0 T) ∧
      motionEnergy v μ ρ σ (coupled P rest.shell) 0 ∈ Ioo 0 ε) ∧
    (∀ᶠ t in 𝓝[>] (0:ℝ), t ∈ Icc 0 T ∧ P t x ∈ core v.R v.z ∧
      t * (‖V x‖ / 2) < ‖P t x - x‖ ∧ density (P t) (P t x) ≠ 1) ∧
    PulseFamily v H W μ p q ρ γ P T x ε

include u

theorem moving_pulse {T : ℝ} {P : ℝ → Space ≃ₜ Space}
    (gas : MHD.Gas μ p ρ γ) (hx : x ∈ core v.R v.z) (pt : 0 < T)
    (h : Cell (core v.R v.z) v.F P μ p ρ γ (Icc 0 T))
    (a : Material.velocity P 0 x ≠ 0) (d : fieldDiv (Material.velocity P 0) x ≠ 0)
    (l : cost (core v.R v.z) μ ρ (Material.velocity P 0) < ε) :
    MovingPulse v H W μ p q ρ γ x ε (Material.velocity P 0) := by
  refine ⟨T,pt,P,rfl,h,?_,?_,h.pulse_family u pt gas.vacuum gas.mass gas.adiabatic hx a d l⟩
  · intro σ ps
    refine ⟨core_solution u h (uniqueDiffOn_Icc pt) gas.mass ps gas.adiabatic,?_⟩
    rw [initial_energy]
    exact ⟨kinetic_pos h.regular v.dom.ci v.dom.oi gas.vacuum gas.mass hx a,l⟩
  have m := moves h.regular h.launch a
  have n := density_changes h.regular h.launch d
  filter_upwards [m.filter_mono (nhdsGT_le_nhdsNE _),n.filter_mono (nhdsGT_le_nhdsNE _),
    self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (gt_mem_nhds pt)] with t b e p q
  have y : 0 < t := p
  have j : t ∈ Icc 0 T := ⟨y.le,le_of_lt q⟩
  exact ⟨j,(h.image j) ▸ mem_image_of_mem _ hx,by rwa [abs_of_pos y] at b,e⟩

/-- Reduction to one specified Cauchy problem. The data, the smoothness and symmetry
hypotheses and genuine nonstationarity are verified here. -/
theorem single_cauchy (gas : MHD.Gas μ p ρ γ) (hx : x ∈ core v.R v.z) (pe : 0 < ε) :
    ∃ (R : ℝ) (r : 0 < R) (V : Space → Space),
      ContDiff ℝ ∞ V ∧ HasCompactSupport V ∧ tsupport V ⊆ core v.R v.z ∧
      V x ≠ 0 ∧ fieldDiv V x ≠ 0 ∧ cost (core v.R v.z) μ ρ V < ε ∧
      Symmetric (MHD.matrix μ p ρ γ (MHD.cutoff x r)) (MHD.metric μ p ρ γ) ∧
      ContDiff ℝ ∞ (MHD.initial x r V v.F) ∧ HasCompactSupport (MHD.initial x r V v.F) ∧
      (Solvable (MHD.matrix μ p ρ γ (MHD.cutoff x r)) (MHD.initial x r V v.F) →
        MovingPulse v H W μ p q ρ γ x ε V) := by
  obtain ⟨R,r,V,m,c,k,l,a,d,e,j,b,z⟩ := MHD.data gas v.dom.oi (inner_side v) hx pe
  have y : ball x R ⊆ core v.R v.z :=
    (ball_subset_ball (by linarith : R ≤ 5*R)).trans (ball_subset_closedBall.trans m)
  refine ⟨R,r,V,c,k,l.trans y,a,d,e,j,b,z,?_⟩
  intro sol
  obtain ⟨T,pt,P,h,g⟩ := MHD.realization gas v.dom.oi (inner_side v) r m l sol
  rw [← g] at a d e ⊢
  exact moving_pulse u gas hx pt h a d e

theorem from_solver (solve : MHD.Solver) (gas : MHD.Gas μ p ρ γ)
    (hx : x ∈ core v.R v.z) (pe : 0 < ε) :
    ∃ V : Space → Space, ContDiff ℝ ∞ V ∧ HasCompactSupport V ∧
      tsupport V ⊆ core v.R v.z ∧ V x ≠ 0 ∧ fieldDiv V x ≠ 0 ∧
      cost (core v.R v.z) μ ρ V < ε ∧ MovingPulse v H W μ p q ρ γ x ε V := by
  obtain ⟨_,_,V,c,k,l,b,d,e,m,a,j,z⟩ := single_cauchy u gas hx pe
  exact ⟨V,c,k,l,b,d,e,z (solve m a j)⟩

end Interior

end Evolution

end WallPath.Nonlinear
end Persist.GraphMetric
end PlasmaLean.Circular.Construction.Flow
