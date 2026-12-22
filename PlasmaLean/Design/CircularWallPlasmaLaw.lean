/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularWallInwardDirection

/-! # Inward flux laws for the plasma regions -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow

open Set Fields Real
open PolynomialField Vacuum Design.RationalStellarator Rotation
open Harmonic Axis Control Forms Contract CircleEquation
open PlasmaLean.Circular.CoilControl.Newton

namespace Persist

open MeasureTheory

open Filter

open Topology Metric

open PhaseData
namespace CurvedFace

theorem middle_law (j i : CurvedFace) {Φ : ℝ → Space ≃ₜ Space} {L : ℝ}
    (m : SmoothPath Φ) (oj : j.Outward (core j.R j.z)) (oi : i.Outward (core i.R i.z))
    (axis : circle 0 ∈ core j.R j.z) (nest : closure (core j.R j.z) ⊆ core i.R i.z)
    (b : RegionField (core i.R i.z \ core j.R j.z) (L • i.X)) :
    i.InwardLaw (range j.toTestFace.map) (core i.R i.z \ core j.R j.z) L Φ := by
  obtain ⟨cp,no,U,vac,sub⟩ := b
  intro A t off
  have z (q) := off (j.toTestFace.map q) (mem_range_self q)
  have eq : j.surfaceRate Φ (fun x => inner ℝ ((L • i.X) x) (A x)) = 0 := by
    simp [surfaceRate,z]
  rw [middle_flux j i m oj oi axis nest cp vac sub no A (test_restrict t _),eq,zero_sub]
  rfl

theorem core_law (j : CurvedFace) {Φ : ℝ → Space ≃ₜ Space} {L : ℝ}
    (m : SmoothPath Φ) (oj : j.Outward (core j.R j.z)) (axis : circle 0 ∈ core j.R j.z)
    (b : RegionField (core j.R j.z) (L • j.X)) :
    j.InwardLaw ∅ (core j.R j.z) L Φ := by
  obtain ⟨cp,no,U,vac,sub⟩ := b
  intro A t _
  exact j.core_flux m oj axis cp vac sub no A (test_restrict t _)

end CurvedFace
end Persist

end PlasmaLean.Circular.Construction.Flow
