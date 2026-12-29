/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphWallFiniteEvolutionDilationLaunch
public import PlasmaLean.Design.CircularMovingGraphWallFiniteEvolutionInteriorEulerian

/-! # One local Eulerian launch suffices for every pulse duration -/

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

variable {T ε : ℝ} {n : ℝ → Space → ℝ} {X L : ℝ → Space → Space}

include u

/-- One positive-time classical Eulerian solution with the given velocity
on the patch gives an entire scaled family. The original equations and
their particle, density and magnetic realizations are retained. -/
theorem pulse_family_from_eulerian (pm : 0 < μ) (pr : 0 < ρ) (pg : 1 < γ) (pe : 0 < ε) :
    ∃ V : Space → Space, ContDiff ℝ ∞ V ∧ HasCompactSupport V ∧
      tsupport V ⊆ core v.R v.z ∧ V (circle 0) ≠ 0 ∧ fieldDiv V (circle 0) ≠ 0 ∧
      cost (core v.R v.z) μ ρ V < ε ∧
      ∀ {T : ℝ} {Ω S : Set Space} {n : ℝ → Space → ℝ} {X L : ℝ → Space → Space},
        0 < T → Ω ⊆ core v.R v.z → tsupport V ⊆ Ω → EqOn (X 0) V Ω →
        System Ω (Icc 0 T) v.F μ p ρ γ n X L → LocalVelocity Ω S (Icc 0 T) X →
        ∃ P : ℝ → Space ≃ₜ Space, Material.velocity P 0 = V ∧
          PulseFamily v H W μ p q ρ γ P T (circle 0) ε ∧
          ∀ t ∈ Icc 0 T, EqOn (spatialVelocity P t) (X t) Ω ∧
            EqOn (density (P t)) (n t) Ω ∧ EqOn (pushField (P t) v.F) (L t) Ω := by
  obtain ⟨V,c,k,l,a,d,e,z⟩ := pulse_family_data u pm pr pg pe
  refine ⟨V,c,k,l,a,d,e,?_⟩
  intro T Ω S n X L pt inc sub w sol h
  obtain ⟨P,cell,r,f⟩ := sol.realize h (convex_Icc 0 T) isCompact_Icc
    (left_mem_Icc.mpr pt.le) (uniqueDiffOn_Icc pt) inc v.dom.ci w sub
  exact ⟨P,r,z pt cell r,f⟩

end Interior

end Evolution
end Nonlinear
end WallPath
end GraphMetric
end Persist
end PlasmaLean.Circular.Construction.Flow
