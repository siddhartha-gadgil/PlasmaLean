/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphWallFiniteEvolutionInteriorInduction

/-! # Classical local Cauchy solutions give moving solutions on the full device -/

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

namespace Interior

variable {Ω K D : Set Space} {P : ℝ → Space ≃ₜ Space} {I : Set ℝ}
    {μ p ρ γ t : ℝ} {B V : Space → Space} {x : Space}

variable {N : ℝ → Space → ℝ} {U G : ℝ → Space → Space}

theorem System.force_law (s : System Ω I B μ p ρ γ N U G) (h : Patch Ω K P I)
    (f : Follows Ω I P U) (k : Convex ℝ I) (h0 : 0 ∈ I) (d : UniqueDiffOn ℝ I)
    (ht : t ∈ I) : ForceLaw Ω B P μ p ρ γ t (G t) (fun x => μ*p*(N t x)^γ) := by
  refine ⟨fun _ hx => s.magnetic_eq h f ht hx k h0,?_,s.flux t ht,s.pressure t ht,
    s.div t ht,?_⟩
  · intro y hy
    simp only [s.density_eq h f ht hy k h0]
  intro y hy
  rw [s.momentum t ht y hy,s.density_eq h f ht hy k h0,s.acceleration_eq h f ht hy (d t ht)]

theorem System.cell (s : System Ω I B μ p ρ γ N U G) (h : Patch Ω K P I)
    (f : Follows Ω I P U) (k : Convex ℝ I) (h0 : 0 ∈ I) (d : UniqueDiffOn ℝ I)
    (inc : Ω ⊆ D) (cp : IsCompact (closure D)) : Cell D B P μ p ρ γ I :=
  h.cell inc cp (fun _ ht => ⟨_,_,s.force_law h f k h0 d ht⟩)

end Interior

variable {i o : CurvedFace} {Ψ : Space ≃ₜ Space}
    {U J D K W : Set Space} {l μ p q b C : ℝ} {j : Jet K 0}
    {A M G F : Map3} {H : Space → Space}
    {v : TraceVacuum l j A M G F} (u : WallData v H μ p q b i o U J D W Ψ C)
variable {ρ σ γ t s : ℝ} {I : Set ℝ} {Y : Space → Space}



namespace Interior

variable {P : ℝ → Space ≃ₜ Space} {Ω S : Set Space}
    {n : ℝ → Space → ℝ} {X L : ℝ → Space → Space} {T : ℝ}

include u

/-- A classical solution is needed only in an interior patch. The
interfaces, the rest of the plasma and the vacuum are continued by the
actual launch equilibrium, and the full class of tests is recovered. -/
theorem from_classical (pt : 0 < T) (pr : 0 < ρ) (ps : 0 < σ) (pg : 1 < γ)
    (inc : Ω ⊆ core v.R v.z)
    (s : System Ω (Icc 0 T) v.F μ p ρ γ n X L)
    (h : Patch Ω S P (Icc 0 T)) (f : Follows Ω (Icc 0 T) P X) :
    Solution v H W μ p q ρ σ γ (coupled P rest.shell) (Icc 0 T) :=
  core_solution u (s.cell h f (convex_Icc 0 T) (left_mem_Icc.mpr pt.le)
    (uniqueDiffOn_Icc pt) inc v.dom.ci) (uniqueDiffOn_Icc pt) pr ps pg

end Interior

end Evolution

end WallPath.Nonlinear
end Persist.GraphMetric
end PlasmaLean.Circular.Construction.Flow
