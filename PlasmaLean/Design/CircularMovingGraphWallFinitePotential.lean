/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphWallFiniteHarmonic
public import PlasmaLean.Design.CircularMovingGraphWallFiniteEuler
public import PlasmaLean.Design.CircularMovingGraphWallFiniteNoExit

/-! # The full potential in physical volumes -/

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

variable {i o : CurvedFace} {Ψ : Space ≃ₜ Space}
    {U J D K W : Set Space} {l μ p q b C : ℝ} {j : Jet K 0}
    {A M G F : Map3} {H : Space → Space}
    {v : TraceVacuum l j A M G F} (u : WallData v H μ p q b i o U J D W Ψ C)
variable {V X Y Z : Space → Space} {f g : Label}

variable {γ h L : ℝ}

variable {T S Φ : Space ≃ₜ Space}

open FiniteLift

/-- The plasma maps are material maps from the original cells. The
field in the vacuum is supplied on the actual gap, with no pullback
in the definition of the magnetic energy. -/
def potential (v : TraceVacuum l j A M G F) (W : Set Space) (μ p q γ : ℝ)
    (Φ T S : Space ≃ₜ Space) (Y : Space → Space) :=
  plasmaEnergy (core v.R v.z) v.F T (μ*p) γ +
  plasmaEnergy (core v.S v.w \ core v.R v.z) v.G S (μ*q) γ +
  Load.energy (W \ Φ '' core v.S v.w) Y

def base (v : TraceVacuum l j A M G F) (H : Space → Space) (W : Set Space) (μ p q γ : ℝ) :=
  potential v W μ p q γ (.refl _) (.refl _) (.refl _) (H+v.correction.Y)

theorem gap_image (w : Chart W V Φ) (D : Set Space) :
    Φ '' (W \ D) = W \ Φ '' D := by rw [image_sdiff Φ.injective,w.keep]

include u

/-- All three energy terms are evaluated on the deformed domains.
The two independent slips give the two material maps. -/
theorem realized (w : Motion i o Ψ W f g V Φ)
    (a : MaterialPath (core v.R v.z) T)
    (d : MaterialPath (core v.S v.w \ core v.R v.z) S)
    (y : Allowed (W \ core v.S v.w) Φ (H+v.correction.Y) Y) :
    ∃ Z, ∃ z : NullFlux (W \ core v.S v.w) Z, ∀ γ : ℝ,
      (Trial.advected u a d z γ).changeEnergy H V μ p q =
      potential v W μ p q γ Φ (T.trans Φ) (S.trans Φ) Y - base v H W μ p q γ := by
  obtain ⟨Z,z,h⟩ := (allowed_iff (outer_side u) w.map).mp y
  refine ⟨Z,z,fun γ => ?_⟩
  rw [Trial.advected_change u a d z γ w,vacuum_change (outer_side u).md w.smooth w.map,h,
    gap_image w.map]
  simp only [base,potential,show ⇑(Homeomorph.refl Space) = id from rfl,image_id]
  ring

end Nonlinear
end WallPath
end GraphMetric
end Persist
end PlasmaLean.Circular.Construction.Flow
