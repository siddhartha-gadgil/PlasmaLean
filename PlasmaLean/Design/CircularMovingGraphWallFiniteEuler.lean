/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphWallFiniteEulerVolume

/-! # Eulerian plasma energies of the two-interface trial -/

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


variable {i o : CurvedFace} {Ψ : Space ≃ₜ Space}
    {U J D K W : Set Space} {l μ p q b C : ℝ} {j : Jet K 0}
    {A M G F : Map3} {H : Space → Space}
    {v : TraceVacuum l j A M G F} (u : WallData v H μ p q b i o U J D W Ψ C)
variable {V X Y Z : Space → Space} {f g : Label}

variable {T S Φ : Space ≃ₜ Space}


namespace Trial

/-- The two material maps give the core and annular volumes bounded by the
common moved surfaces, even when their tangential slips differ. -/
theorem advected_domains
    (a : MaterialPath (core v.R v.z) T)
    (d : MaterialPath (core v.S v.w \ core v.R v.z) S) (Φ : Space ≃ₜ Space) :
    T.trans Φ '' core v.R v.z = Φ '' core v.R v.z ∧
    S.trans Φ '' (core v.S v.w \ core v.R v.z) = (Φ '' core v.S v.w) \ (Φ '' core v.R v.z) :=
  ⟨a.moved Φ,(d.moved Φ).trans (image_sdiff Φ.injective _ _)⟩

/-- Material rearrangement followed by the common shape change.
Both plasma terms are now energy differences on their own physical images.
The remaining term is the vacuum energy in reference coordinates. -/
theorem advected_change (a : MaterialPath (core v.R v.z) T)
    (d : MaterialPath (core v.S v.w \ core v.R v.z) S)
    (z : NullFlux (W \ core v.S v.w) Z) (γ : ℝ) (w : Motion i o Ψ W f g V Φ) :
    (advected u a d z γ).changeEnergy H V μ p q =
      (plasmaEnergy (core v.R v.z) v.F (T.trans Φ) (μ*p) γ -
        plasmaEnergy (core v.R v.z) v.F (Homeomorph.refl _) (μ*p) γ) +
      (plasmaEnergy (core v.S v.w \ core v.R v.z) v.G (S.trans Φ) (μ*q) γ -
        plasmaEnergy (core v.S v.w \ core v.R v.z) v.G (Homeomorph.refl _) (μ*q) γ) +
      excess (W \ core v.S v.w) V (H+v.correction.Y) Z (fun _ => 1) 0 γ := by
  simp only [changeEnergy,advected,a.change w.map (inner_side v),d.change w.map (middle_side u)]

/-- With zero tangential slip, the material map is the common chart itself. -/
theorem reference_change (γ : ℝ) (w : Motion i o Ψ W f g V Φ) :
    (reference u γ).changeEnergy H V μ p q =
      (plasmaEnergy (core v.R v.z) v.F Φ (μ*p) γ -
        plasmaEnergy (core v.R v.z) v.F (Homeomorph.refl _) (μ*p) γ) +
      (plasmaEnergy (core v.S v.w \ core v.R v.z) v.G Φ (μ*q) γ -
        plasmaEnergy (core v.S v.w \ core v.R v.z) v.G (Homeomorph.refl _) (μ*q) γ) +
      excess (W \ core v.S v.w) V (H+v.correction.Y) 0 (fun _ => 1) 0 γ := by
  simp only [changeEnergy,reference,w.map.reference_change (inner_side v),
    w.map.reference_change (middle_side u)]

end Trial

end WallPath.Nonlinear
end Persist.GraphMetric
end PlasmaLean.Circular.Construction.Flow
