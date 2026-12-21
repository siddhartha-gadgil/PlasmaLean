/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularChartRank
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv
import Mathlib.MeasureTheory.Measure.OpenPos

/-! # Positive volume for open sets of initial states -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow
open PolynomialField Vacuum Design.RationalStellarator Real Rotation
open Set Harmonic Axis Filter Control
open scoped Topology

variable {p : Poly} {g : Flow p π} {θ : ℝ}

namespace PhaseData
variable (D : PhaseData g θ)


open MeasureTheory

theorem state_open (hh : IsHarmonic p) (hp : Seed.Fits p) (u : ℝ) :
    𝓝 (D.state (u,2-cos θ,0)) ≤ Filter.map D.state (𝓝 (u,2-cos θ,(0:Plane))) := by
  have h := D.state_smooth hh hp u 1
  have d := h.hasStrictFDerivAt (h.differentiableAt (by simp)).hasFDerivAt (by simp)
  exact (d.map_nhds_eq_of_surj
    (LinearMap.range_eq_top.mpr (D.state_onto hh hp u).self_of_nhds)).symm.le

theorem state_volume (hh : IsHarmonic p) (hp : Seed.Fits p) (u : ℝ)
    {S : Set (ℝ × ℝ × Plane)} (hs : S ∈ 𝓝 (u,2-cos θ,(0:Plane))) :
    ∃ U : Set (Euclid3 × ℝ), IsOpen U ∧ D.state (u,2-cos θ,0) ∈ U ∧
      0 < volume U ∧ U ⊆ D.state '' S := by
  have h := D.state_open hh hp u (Filter.image_mem_map hs)
  obtain ⟨U,hu,ho,hx⟩ := mem_nhds_iff.mp h
  exact ⟨U,ho,hx,ho.measure_pos volume ⟨_,hx⟩,hu⟩

end PhaseData
end PlasmaLean.Circular.Construction.Flow
