/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphWallFiniteEvolutionDriftTravelling

/-! # Travelling interfaces on every reference device -/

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

open Material WallVacuum Interior
namespace Drift

open Stress

variable {τ b : ℝ} (w : Device τ b) {ρ σ γ ε a S T : ℝ} {φ : Space → ℝ}
    {P : ℝ → Space ≃ₜ Space}

/-- One launch, simultaneously at its original densities and with an
arbitrary prescribed duration by common density rescaling. The kinetic
floor and ceiling and the displacement at the final time are unchanged. -/
theorem travelling_family (pr : 0 < ρ) (ps : 0 < σ) (pg : 1 < γ) (pε : 0 < ε) :
    ∃ a > (0:ℝ), ∃ T > (0:ℝ), ∃ e > 0, ∃ P : ℝ → Space ≃ₜ Space,
      Travelling w ρ σ γ T e ε a P ∧
      ∀ S > 0,
        let r := T/S
        Travelling w (ρ/r^2) (σ/r^2) γ S e ε (r*a) (Evolution.dilate r P) ∧
        Evolution.dilate r P S = P T := by
  obtain ⟨φ,d⟩ := exists_cut w.v.dom.ci w.v.dom.oo w.v.nested
  obtain ⟨a,pa,T,pT,e,pe,P,f,h⟩ := small_drift w pr ps pg pε d
  refine ⟨a,pa,T,pT,e,pe,P,travel w pa d f h,?_⟩
  intro S pS r
  have k : 0 < r := div_pos pT pS
  refine ⟨travel w (mul_pos k pa) d (f.duration pT pS) ?_,duration_endpoint P T pS⟩
  intro t ht
  obtain ⟨z,b⟩ := h (r*t) (mapsTo_duration pT pS ht)
  refine ⟨z.rescale,?_⟩
  change Evolution.motionEnergy w.v pulsePermeability (ρ/r^2) (σ/r^2) ((paths P).dilate r) t ∈ _
  rwa [motionEnergy_dilate k.ne']

end Drift
end Evolution
end Nonlinear
end WallPath
end GraphMetric
end Persist
end PlasmaLean.Circular.Construction.Flow
