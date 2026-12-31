/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedWallPhysicalFastWidthDouble

/-! # Separation of the two scale conditions in the smoothing layer -/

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

theorem admissible {A B u : ℝ} {Ω : Set Space} {g : Sources}
    (h : LayerBounds A B w L Ω g) (a : 0 < A) (b : 0 < B)
    (pl : 0 < L) (pu : 0 < u) (small : B*(w/L) ≤ u)
    (big : Matched.width A B u ≤ w) : Admissible u (B * ceiling) g.data := by
  apply h.admissible a b pu big
  rw [div_le_iff₀ pu,mul_comm L]
  rwa [← mul_div_assoc,div_le_iff₀ pl] at small

/-- Stress smallness fixes the relative thickness. A positive physical thickness
of any size suffices for regularity. Its only remaining restriction for
particle preparation is the exact pointwise sign. -/
theorem Calibration.layers (h : Calibration (calibrated z) q η Rₘ C)
    {A B : ℝ} {Ω : Set Space} {g : Sources}
    (k : LayerBounds A B w L Ω g) (a : 0 < A) (b : 0 < B)
    (pw : 0 < w) (pl : 0 < L) (small : B*(w/L) ≤ η) :
    ((∀ p, 0 ≤ Matched.launch z q g.data p) →
      Nonempty (SpatialLaunch z q Rₘ (2*C) (B * ceiling) Ω g.data)) ∧
    (Matched.width A B η / 2 ≤ w → ∀ p, 0 ≤ Matched.launch z q g.data p) := by
  have s (x v) : |⟪g.stress x v,v⟫| ≤ η*g.pressure x*‖v‖^2 :=
    (k.stress x v).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right small (k.nonneg a x)) (sq_nonneg _))
  have p := h.tol
  constructor
  · let u := max η (Matched.gain A B / (w*A))
    have le : η ≤ u := le_max_left _ _
    have pu := p.trans_le le
    have d : Matched.width A B u ≤ w := by
      rw [Matched.width,div_le_iff₀ (mul_pos pu a)]
      have y : Matched.gain A B ≤ u*(w*A) :=
        (div_le_iff₀ (mul_pos pw a)).mp (le_max_right _ _)
      linarith only [y]
    exact h.launch (k.regular a pw)
      (admissible k a b pl pu (small.trans le) d) s
  intro l x
  have d : Matched.width A B (2*η) ≤ w := by
    rw [show Matched.width A B (2*η) = Matched.width A B η / 2 from by
      unfold Matched.width; ring]
    exact l
  have j := admissible k a b pl (mul_pos zero_lt_two p)
    (small.trans (by linarith only [p])) d
  exact h.double (j.scale x.1) (j.pressure x.1) _ (s x.1) (j.current x.1) x.2

end Width

end WallPhysical
end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
