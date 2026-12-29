/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphWallFiniteEvolutionControl
public import PlasmaLean.Design.CircularMovingGraphWallFiniteEvolutionRestVacuum

/-! # The conserved surplus from an undeformed launch -/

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

def motionEnergy (v : TraceVacuum l j A M G F) (μ ρ σ : ℝ) (m : Paths) (t : ℝ) :=
  kinetic (core v.R v.z) m.inner μ ρ t +
  kinetic (core v.S v.w \ core v.R v.z) m.shell μ σ t

theorem motion_nonneg (v : TraceVacuum l j A M G F) (m : Paths) (t : ℝ)
    (pm : 0 ≤ μ) (pr : 0 ≤ ρ) (ps : 0 ≤ σ) : 0 ≤ motionEnergy v μ ρ σ m t :=
  add_nonneg (kinetic_nonneg _ _ pm pr t) (kinetic_nonneg _ _ pm ps t)

include u

theorem decomposition (h : MotionOn v W m I) (ht : t ∈ I)
    (a : Gap.Static (W \ core v.S v.w) (H+v.correction.Y) (m.gap t) Y) (γ ρ σ : ℝ) :
    totalEnergy v H W μ p q ρ σ γ m t =
      potential v W μ p q γ (m.gap t) (m.inner t) (m.shell t) Y + motionEnergy v μ ρ σ m t := by
  obtain ⟨Z,z,rfl⟩ := a.reference (outer_side u) (h.chart t ht)
  rw [totalEnergy,z.value (outer_side u) (h.chart t ht),
    ← Gap.energy (outer_side u).md (h.chart t ht),gap_image (h.chart t ht)]
  unfold potential motionEnergy
  ring

/-- Both plasma motions and the gap chart start at the identity. -/
def Launch (m : Paths) :=
  m.inner 0 = Homeomorph.refl _ ∧ m.shell 0 = Homeomorph.refl _ ∧ m.gap 0 = Homeomorph.refl _

theorem initial (a : Launch m) (γ ρ σ : ℝ) :
    totalEnergy v H W μ p q ρ σ γ m 0 =
      base v H W μ p q γ + motionEnergy v μ ρ σ m 0 := by
  unfold totalEnergy base potential motionEnergy
  rw [a.1,a.2.1,a.2.2,Rest.vacuum_energy u,Homeomorph.refl_apply,image_id]
  ring

theorem payment (h : MotionOn v W m I) (k : Convex ℝ I) (d : UniqueDiffOn ℝ I)
    (a : Launch m) (pg : 1 < γ) (eq : ∀ r ∈ I, Equations v H W μ p q ρ σ γ m r)
    (hs : 0 ∈ I) (ht : t ∈ I) :
    ∃ Y, Allowed (W \ core v.S v.w) (m.gap t) (H+v.correction.Y) Y ∧
      potential v W μ p q γ (m.gap t) (m.inner t) (m.shell t) Y - base v H W μ p q γ =
        motionEnergy v μ ρ σ m 0 - motionEnergy v μ ρ σ m t := by
  obtain ⟨Y,y,_⟩ := eq t ht
  refine ⟨Y,y.flux,?_⟩
  have e := conserve u h k d pg eq hs ht
  rw [decomposition u h ht y,initial u a] at e
  linarith only [e]

end Evolution
end Nonlinear
end WallPath
end GraphMetric
end Persist
end PlasmaLean.Circular.Construction.Flow
