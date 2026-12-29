/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphWallFiniteEvolutionDriftMagneticPair

/-! # Changing magnetic fields and compression in one moving-interface family -/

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

namespace Drift

open Hyperbolic Interior

variable {φ : Space → ℝ} {T L τ : ℝ}
  {Z : Space → ℝ → Profile MHD.Index} {P : Space → ℝ → Space ≃ₜ Space}

include u

theorem MovingFamily.magnetic_change {h β : ℝ}
    (d : Collar φ (core v.R v.z) (core v.S v.w) v.G h β)
    (a : MovingFamily v H W μ p q ρ σ γ φ L τ Z P)
    {c : Space} (hc : c ∈ closedBall (0:Space) L) (n : c ≠ 0) :
    ∃ t ∈ Ioc 0 τ, CoupledChanges (P c) v.G (‖c‖/h) β t
      (core v.S v.w \ closure (core v.R v.z)) :=
  d.changes v.dom.oo (middle_side u) n (a.solve _ hc).motion.shell (a.run _ hc).start
    (a.launch _ hc) a.positive (fun t ht => ((a.run _ hc).slice t ht).positive)

/-- One collar is chosen before the speed ceiling or direction. Every
nonzero launch changes the physical magnetic field on both an open
compressing ball and an open expanding ball. The geometric rate factor
is fixed by the pressure jump and the chosen collar width. The interval
and ball radii for these lower bounds may depend on the velocity. -/
theorem magnetic_solution (pm : 0 < μ) (pq : q < p) (q₀ : 0 < q) (pr : 0 < ρ)
    (ps : 0 < σ) (pg : 1 < γ) {R : ℝ} (r : 0 < R) :
    ∃ h ∈ Ioc 0 R, ∃ φ, Collar φ (core v.R v.z) (core v.S v.w) v.G h (√(2*μ*(p-q))) ∧
      ∀ L > (0:ℝ), ∃ τ Z P, MovingFamily v H W μ p q ρ σ γ φ L τ Z P ∧
        EquilibriumLimit φ v.G Z τ ∧
        (∀ ε > (0:ℝ), ∃ δ > (0:ℝ), ∀ c ∈ closedBall (0:Space) δ, c ∈ closedBall (0:Space) L ∧
          RestBound (core v.R v.z) v.G (P c) (Icc 0 τ) ε) ∧
        ∀ c ∈ closedBall (0:Space) L, c ≠ 0 →
          ∃ t ∈ Ioc 0 τ, CoupledChanges (P c) v.G (‖c‖/h) (√(2*μ*(p-q))) t
            (core v.S v.w \ closure (core v.R v.z)) := by
  have y := mul_pos (mul_pos (by norm_num : (0:ℝ) < 2) pm) (sub_pos.mpr pq)
  obtain ⟨h,w,φ,d⟩ := exists_collar v.dom.ci v.dom.oo v.nested (middle_side u)
    (Real.sqrt_pos.mpr y) (supporting u pm pq) r
  refine ⟨h,w,φ,d,?_⟩
  intro L pL
  obtain ⟨τ,Z,P,a,b,g⟩ := uniform_solution u pm q₀ pr ps pg d.toCut L pL
  exact ⟨τ,Z,P,a,b,g,fun _ hc n => MovingFamily.magnetic_change u d a hc n⟩

end Drift

end Evolution
end Nonlinear
end WallPath
end GraphMetric
end Persist
end PlasmaLean.Circular.Construction.Flow
