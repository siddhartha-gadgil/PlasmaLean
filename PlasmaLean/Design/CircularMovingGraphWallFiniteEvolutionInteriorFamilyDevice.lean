/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphWallFiniteEvolutionInteriorFamilyStability

/-! # A common physical pulse for all launches in the prescribed Sobolev class -/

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

variable {a : Space} {R L : ℝ}

include u

/-- The initial magnetic field is the full equilibrium field. The
support condition and the H⁸ bound concern the velocity alone. Neither
density nor time is rescaled in this result. -/
theorem stable_family (gas : MHD.Gas μ p ρ γ) (r : 0 < R)
    (m : closedBall a (5*R) ⊆ core v.R v.z) (l : 0 ≤ L) :
    ∃ τ > (0:ℝ), ∃ P : MHD.Velocities a R L → ℝ → Space ≃ₜ Space,
      (∀ f, Material.velocity (P f) 0 = f.val ∧
        Cell (core v.R v.z) v.F (P f) μ p ρ γ (Icc 0 τ) ∧
        ∀ σ > 0, Solution v H W μ p q ρ σ γ (coupled (P f) rest.shell) (Icc 0 τ) ∧
          motionEnergy v μ ρ σ (coupled (P f) rest.shell) 0 =
            cost (core v.R v.z) μ ρ f.val) ∧
      (∀ f, ∀ ε > 0, ∀ᶠ g in 𝓝 f, MHD.Close v.F (P g) (P f) τ ε) ∧
      ∀ ε > 0, ∃ δ > (0:ℝ), ∀ f, cost (core v.R v.z) μ ρ f.val < δ →
        ∀ i, ∀ w ∈ words 4, ∀ t ∈ Icc 0 τ, ∀ x : Space,
          |Limit.jet (MHD.physical v.F (P f) t) i w x -
            Limit.jet (MHD.quiet v.F t) i w x| < ε := by
  obtain ⟨T,D,τ,Z,P,h,c⟩ := MHD.continuous_branch gas v.dom.oi (inner_side v) r m L
  have j := (ball_subset_ball (by linarith : R ≤ 5*R)).trans
    (ball_subset_closedBall.trans m)
  refine ⟨τ,h.interval.1,P,?_,fun f _ e => h.depend c f e,fun _ e => h.stability c gas j l e⟩
  intro f
  refine ⟨h.start f,h.cell f,?_⟩
  intro σ ps
  refine ⟨core_solution u (h.cell f) (uniqueDiffOn_Icc h.interval.1)
    gas.mass ps gas.adiabatic,?_⟩
  rw [initial_energy,h.start]

end Interior

end Evolution

end WallPath.Nonlinear
end Persist.GraphMetric
end PlasmaLean.Circular.Construction.Flow
