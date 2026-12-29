/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphWallFiniteEvolutionGraphs

/-! # Shape and mass bounds independent of the small vacuum chart -/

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

def Controls (v : TraceVacuum l j A M G F) (i o : CurvedFace) (W : Set Space)
    (μ p q C : ℝ) (f g : Label) (P Q : Space ≃ₜ Space) (E : ℝ) :=
  ∃ field ≥ (0:ℝ), ∃ heat ≥ (0:ℝ),
    i.loadHalf f + o.loadHalf g ≤ C * field ∧
    μ * min p q * (materialDensityError v P Q)^2 ≤ 2 * volume.real W * heat ∧
    field/4 + (weightedRow i f f + weightedRow o g g)/2 + heat ≤ E

theorem Controls.surface {P Q : Space ≃ₜ Space} {f g : Label} {E : ℝ}
    (a : Controls v i o W μ p q C f g P Q E) :
    (weightedRow i f f + weightedRow o g g)/2 ≤ E := by
  obtain ⟨_,b,_,c,_,_,e⟩ := a
  linarith only [b,c,e]

include u

/-- Common thresholds for arbitrary small supported graph extensions
and both independent material endpoints. -/
theorem potential_control (pm : 0 ≤ μ) (pp : 0 ≤ p) (pq : 0 ≤ q) :
    ∃ τ > (0:ℝ), ∃ δ > (0:ℝ), ∀ f g : Label, FiniteLift.Regular f → FiniteLift.Regular g →
    radius f g ≤ δ → ∀ χ : Space ≃ₜ Space, Graphs i o Ψ W f g χ →
    ∀ P Q : Space ≃ₜ Space,
      Deforms (core v.R v.z) (χ '' core v.R v.z) τ P →
      Deforms (core v.S v.w \ core v.R v.z) (χ '' (core v.S v.w \ core v.R v.z)) τ Q →
      ∀ Y, Allowed (W \ core v.S v.w) χ (H+v.correction.Y) Y →
      ∀ γ > (1:ℝ), Controls v i o W μ p q C f g P Q
        (potential v W μ p q γ χ P Q Y - base v H W μ p q γ) := by
  obtain ⟨η,pη,c⟩ := Endpoint.radius u
  obtain ⟨δ,l,w⟩ := material_charts u pm pp pq (lt_min (half_pos pη) (by norm_num : (0:ℝ) < 1/4))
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

end Evolution
end Nonlinear
end WallPath
end GraphMetric
end Persist
end PlasmaLean.Circular.Construction.Flow
