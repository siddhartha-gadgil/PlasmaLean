/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedWallPhysicalFastWidthFixed

/-! # Both directions of the width test and an actual endpoint launch -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
open Fields MeasureTheory Set Filter Topology Metric
open Bath.Burn Bath.Burn.Rel
open scoped NNReal ENNReal ContDiff RealInnerProductSpace

open Layer
namespace Matched
open PhaseData CoilControl CoilControl.SmoothBoundary CurvedFace Dilute.FirstFlux
open Fields.QSRank Vacuum RelBackground
open scoped Classical

namespace Resolved
open Kernel Flight Flight.Species Rel.Mild MaxwellGroup
open Pulse Pulse.Exterior Column Mollifier
open scoped Pointwise

namespace WallPhysical
namespace Width
variable {τ β c w Λ L M e : ℝ} {v : Device τ β}
    {x : Zone v.a c 1} {y : Zone v.a c 0.9}
    {u : Traces v} {J : Gaps u} {W : Set Space}
    {r R Rₘ C K P q l η : ℝ} {j : Space} {S : Ray.MatrixField}
    {D : ℝ → Ray.MatrixField}
    {a : Preparation} {N : ℝ} {z : Zone a c N}

variable {b : Family J x q M 10} {δ : ℝ}

theorem Fixed.test (g : Fixed b W D δ) (r₀ : r ∈ Ioc (0:ℝ) δ) (pw : 0 < w) :
    (∀ p, 0 ≤ launch x q (J.state w (w/r) (D r)) p) ↔
      threshold J x q r (D r) ≤ w := by
  have pr := r₀.1
  have s : w/(w/r) = r := by field_simp
  have p := g.sign pw (div_pos pw pr) (by rw [s]; exact r₀.2)
  rwa [s] at p

/-- The threshold is an obstruction for the specified matched distribution,
independently of every scattering strength and of the choice of phase cap. -/
theorem Fixed.negative (g : Fixed b W D δ) (r₀ : r ∈ Ioc (0:ℝ) δ)
    (pw : 0 < w) (low : w < threshold J x q r (D r)) :
    ∃ p, launch x q (J.state w (w/r) (D r)) p < 0 := by
  by_contra! h
  exact (not_le.mpr low) ((g.test r₀ pw).mp h)

/-- A fixed relative smoothing radius determines exactly one lower endpoint
in physical width, with the overall dilation given by L = w/r. -/
theorem Fixed.iff (g : Fixed b W D δ) (r₀ : r ∈ Ioc (0:ℝ) δ) (pw : 0 < w) :
    Nonempty (Loaded b W D w (w/r)) ↔ threshold J x q r (D r) ≤ w := by
  have pr := r₀.1
  have s : w/(w/r) = r := by field_simp
  constructor
  · rintro ⟨d⟩
    apply (g.test r₀ pw).mp
    intro p
    have h := (d.initial.cap p).1
    rwa [s] at h
  exact fun h => g.load pw (div_pos pw pr) (by rw [s]; exact r₀.2) (by rwa [s])

/-- The attainable endpoint and its explicit comparison with the old
sufficient-width expression. No limit of kinetic solutions is needed. -/
theorem Fixed.endpoint (g : Fixed b W D δ) (r₀ : r ∈ Ioc (0:ℝ) δ) :
    let a := threshold J x q r (D r)
    a ∈ Ioc (0:ℝ) (b.w₀ / 2) ∧ Nonempty (Loaded b W D a (a/r)) := by
  have h := g.price r r₀
  exact ⟨h,(g.iff r₀ h.1).mpr le_rfl⟩

/-- One geometry and one family of balanced corrections work for every
calibration. For each calibration the kinetic constants are fixed before
the two spatial scales, including all endpoint preparations. -/
theorem device (v : Device τ β) (o : IsOpen W) (i : faces v ⊆ W) :
    ∃ u : Traces v, ∃ J : Gaps u, ∃ M : ℝ, ∃ D : ℝ → Ray.MatrixField,
      Fitted J W M D ∧
      ∀ {c : ℝ} (x : Zone v.a c 1) (y : Zone v.a c 0.9) {q : ℝ}, 0 < q →
      ∃ b : Family J x q M 10, Covers b y ∧ ∃ δ : ℝ, Fixed b W D δ := by
  obtain ⟨u⟩ := Mollifier.traces v
  obtain ⟨J⟩ := Mollifier.gaps u
  obtain ⟨M,D,_,g⟩ := geometry J o i
  exact ⟨u,J,M,D,g.fitted,fun x y _ p => g.family x y p⟩

end Width

end WallPhysical
end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
