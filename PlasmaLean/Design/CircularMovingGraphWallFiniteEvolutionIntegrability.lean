/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphWallFiniteEvolutionVelocity

/-! # Integrability of all three terms in the weak momentum equation -/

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

include u

theorem integrable (h : MotionOn v W m I) (ht : t ∈ I)
    (a : Gap.Static (W \ core v.S v.w) (H+v.correction.Y) (m.gap t) Y)
    {X Z L : Space → Space} (w : Test v W m t X Z L) (ρ σ γ : ℝ) :
    IntegrableOn (spatialWork v.F m.inner μ p ρ γ t X) (m.inner t '' core v.R v.z) ∧
    IntegrableOn (spatialWork v.G m.shell μ q σ γ t Z)
      (m.shell t '' (core v.S v.w \ core v.R v.z)) ∧
    IntegrableOn (first L Y 0) (m.gap t '' (W \ core v.S v.w)) := by
  have c := inner_side v
  have d := middle_side u
  have e := outer_side u
  exact ⟨spatial_integrable h.inner (h.corePos t ht) c.cp c.md (side_mem c) μ p ρ γ w.inner,
    spatial_integrable h.shell (h.shellPos t ht) d.cp d.md (side_mem d) μ q σ γ w.shell,
    first_integrable (moved_compact _ e.cp)
      ((m.gap t).measurableEmbedding.measurableSet_image' e.md) a.flux.1
      (continuousOn_const (c := (0:ℝ))) w.gap⟩

/-- The magnetic part of the equations has a solution for every
admissible chart, independently of plasma accelerations. -/
theorem static_field (h : MotionOn v W m I) (ht : t ∈ I) :
    ∃ Y, Gap.Static (W \ core v.S v.w) (H+v.correction.Y) (m.gap t) Y ∧
      HarmonicField (m.gap t '' (W \ core v.S v.w)) Y := by
  obtain ⟨y,a,o,_⟩ := least_vacuum (outer_side u) (h.chart t ht)
  exact ⟨y,⟨a,fun _ z => Gap.NullFlux.orthogonal z o⟩,
    fun _ c s => a.div (outer_side u) (h.chart t ht) c s,
    fun _ c s => curl_zero (moved_compact _ (outer_side u).cp) o c s⟩

end Evolution
end Nonlinear
end WallPath
end GraphMetric
end Persist
end PlasmaLean.Circular.Construction.Flow
