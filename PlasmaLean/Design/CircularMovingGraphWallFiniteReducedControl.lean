/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphWallFiniteReducedTrial

/-! # Energy controls for the fourth-moment neighborhood -/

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

namespace Reduced

open Material WallVacuum FiniteLift

open Evolution

variable {i o : CurvedFace} {Ψ : Space ≃ₜ Space}
    {U J D K W : Set Space} {l μ p q b C : ℝ} {j : Jet K 0}
    {A M G F : Map3} {H : Space → Space}
    {v : TraceVacuum l j A M G F} (u : WallData v H μ p q b i o U J D W Ψ C)
variable {ρ σ γ t s : ℝ} {I : Set ℝ} {Y : Space → Space}

variable {m : Paths}


include u in
/-- Common thresholds for arbitrary small supported graph extensions
and both independent material endpoints. -/
theorem material_control (pm : 0 ≤ μ) (pp : 0 ≤ p) (pq : 0 ≤ q) :
    ∃ τ > (0:ℝ), ∃ δ > (0:ℝ), ∀ f g : Label, FiniteLift.Regular f → FiniteLift.Regular g →
    distance f g ≤ δ → ∀ χ : Space ≃ₜ Space, Graphs i o Ψ W f g χ →
    ∀ P Q : Space ≃ₜ Space,
      Deforms (core v.R v.z) (χ '' core v.R v.z) τ P →
      Deforms (core v.S v.w \ core v.R v.z) (χ '' (core v.S v.w \ core v.R v.z)) τ Q →
      ∀ Y, Allowed (W \ core v.S v.w) χ (H+v.correction.Y) Y →
      ∀ γ > (1:ℝ), Controls v i o W μ p q C f g P Q
        (potential v W μ p q γ χ P Q Y - base v H W μ p q γ) := by
  obtain ⟨η,pη,c⟩ := Endpoint.radius u
  obtain ⟨δ,l,w⟩ := trial_charts u pm pp pq (lt_min (half_pos pη) (by norm_num : (0:ℝ) < 1/4))
  refine ⟨η/2,half_pos pη,δ,l,?_⟩
  intro f g cf cg d χ graph P Q a b Y y γ pg
  obtain ⟨V,Φ,k,_,z,bd⟩ := w f g cf cg d

  have first : Size V (η/2) :=
    fun x => ⟨(z x).1.trans (min_le_left ..),(z x).2.trans (min_le_left ..)⟩
  have second : Size V (1/4) :=
    fun x => ⟨(z x).1.trans (min_le_right ..),(z x).2.trans (min_le_right ..)⟩
  obtain ⟨h₁,h₂,test⟩ := graph.compatible u k second
  rw [h₁] at a
  rw [image_sdiff χ.injective,h₁,h₂] at b
  obtain ⟨r,e,h⟩ := material_trial u c k first a b (test Y y) pg pm pp pq
  obtain ⟨fn,hn,hi,est⟩ := bd γ pg r
  refine ⟨_,fn,_,hn,hi,h,?_⟩
  rw [e] at est
  unfold potential
  rw [h₂]
  exact est

def Control (v : TraceVacuum l j A M G F) (H : Space → Space) (W : Set Space)
    (μ p q C : ℝ) (i o : CurvedFace) (Ψ : Space ≃ₜ Space) (δ : ℝ) :=
  ∀ {ρ σ γ : ℝ} {m : Paths} {I : Set ℝ}, Solution v H W μ p q ρ σ γ m I →
    IsCompact I → Convex ℝ I → UniqueDiffOn ℝ I → 0 ∈ I →
    ∀ t ∈ I, ∀ f g, FiniteLift.Regular f → FiniteLift.Regular g → distance f g ≤ δ →
    Graphs i o Ψ W f g (m.gap t) →
    Controls v i o W μ p q C f g (m.inner t) (m.shell t)
      (Evolution.motionEnergy v μ ρ σ m 0 - Evolution.motionEnergy v μ ρ σ m t)

include u in
/-- The loss of kinetic energy pays for the shape, the half-order
trace load and the density error. Only the current vacuum chart must
be small. There is no bound on accumulated material displacement. -/
theorem control (pm : 0 ≤ μ) (pp : 0 ≤ p) (pq : 0 ≤ q) :
    ∃ δ > (0:ℝ), Control v H W μ p q C i o Ψ δ := by
  obtain ⟨δ,l,w⟩ := trial_charts u pm pp pq (by norm_num : (0:ℝ) < 1/4)
  refine ⟨δ,l,?_⟩
  intro ρ σ γ m I sol ki k d hs t ht f g cf cg small graph
  obtain ⟨V,Φ,a,_,z,bd⟩ := w f g cf cg small
  obtain ⟨Y,y,e⟩ := payment u sol.motion k d sol.launch sol.adiabatic sol.equations hs ht
  rw [← e]
  exact bound u sol.motion ki k.isPreconnected hs ht sol.launch graph a z bd y
    pm pp pq sol.adiabatic

end Reduced
end Nonlinear
end WallPath
end GraphMetric
end Persist
end PlasmaLean.Circular.Construction.Flow
