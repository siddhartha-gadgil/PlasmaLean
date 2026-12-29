/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphWallFiniteRelativeFlux
public import PlasmaLean.Design.CircularMovingGraphWallFiniteEvolutionTrace

/-! # Compatibility with the energy chart and the actual conserved quantity -/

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

/-- Both boundaries are the normal graphs in the material chart.
The plasma particles themselves need not follow normal rays. -/
structure Graphs (i o : CurvedFace) (Ψ : Space ≃ₜ Space) (W : Set Space)
    (f g : Label) (χ : Space ≃ₜ Space) : Prop where
  small : Relative.Small W χ
  inner : ∀ q, χ (movedPoint Ψ i q) = movedPoint Ψ i q + f q • movedNormal Ψ i q
  outer : ∀ q, χ (movedPoint Ψ o q) = movedPoint Ψ o q + g q • movedNormal Ψ o q

variable {f g : Label} {χ Φ : Space ≃ₜ Space} {V : Space → Space}

include u

theorem Graphs.compatible (h : Graphs i o Ψ W f g χ) (w : Motion i o Ψ W f g V Φ)
    (z : Size V (1/4)) :
    χ '' core v.R v.z = Φ '' core v.R v.z ∧
    χ '' core v.S v.w = Φ '' core v.S v.w ∧
    ∀ Y, Allowed (W \ core v.S v.w) χ (H+v.correction.Y) Y →
      Allowed (W \ core v.S v.w) Φ (H+v.correction.Y) Y := by
  have a : Relative.Small W Φ := ⟨V,w.map,w.smooth,z,w.wall.supp⟩
  have k : EqOn χ Φ (range (torusMap v.R v.z)) := by
    rw [← u.first]
    rintro _ ⟨q,rfl⟩
    rw [w.map.chart,w.inner,h.inner]
  have l : EqOn χ Φ (range (torusMap v.S v.w)) := by
    rw [← u.last]
    rintro _ ⟨q,rfl⟩
    rw [w.map.chart,w.outer,h.outer]
  exact ⟨Relative.cell h.small a k,Relative.cell h.small a l,fun _ =>
    Relative.allowed h.small a l (outer_side u) v.dom.outer v.dom.oo v.dom.co
      u.wall.cp (subset_closure.trans u.gap)⟩

theorem conserve (h : MotionOn v W m I) (k : Convex ℝ I) (d : UniqueDiffOn ℝ I)
    (pg : 1 < γ) (eq : ∀ r ∈ I, Equations v H W μ p q ρ σ γ m r) (hs : s ∈ I) (ht : t ∈ I) :
    totalEnergy v H W μ p q ρ σ γ m t = totalEnergy v H W μ p q ρ σ γ m s :=
  conserved u h k d pg (fun _ hr => MotionOn.kinematic u h hr (d _ hr)) eq hs ht

end Evolution
end Nonlinear
end WallPath
end GraphMetric
end Persist
end PlasmaLean.Circular.Construction.Flow
