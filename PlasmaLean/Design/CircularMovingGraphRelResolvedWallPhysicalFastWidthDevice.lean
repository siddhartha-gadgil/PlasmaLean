/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedWallPhysicalFastWidthPositive

/-! # Endpoint width and quantitative comparison on each admissible reference layer -/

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

/-- The previous sufficient physical thickness for the given tolerance. -/
def sufficient (M η : ℝ) :=
  Matched.width (minimum 32 28.8) (maximum 32 28.8 M) η

theorem Calibration.sufficient_pos (h : Calibration (calibrated z) q η Rₘ C) (M : ℝ) :
    0 < sufficient M η :=
  width_pos (minimum_pos (by norm_num) (by norm_num)) (maximum_pos ..) h.tol

theorem Calibration.thin (h : Calibration (calibrated z) q η Rₘ C)
    (a : Valid (w/L) R 1 32 28.8 M (J.input S))
    (pw : 0 < w) (pl : 0 < L) (rr : w/L < R)
    (s : maximum 32 28.8 M * (w/L) ≤ η) (l : sufficient M η / 2 ≤ w) :
    Fits (calibrated z) q (reference J (w/L) S) (w/L) w := by
  have k : w < L*R := by rw [mul_comm]; exact (div_lt_iff₀ pl).mp rr
  have t := (a.dilate pl).layers pw k pl (by norm_num) (by norm_num)
  exact (sign_iff z q pw pl a).mp
    ((h.layers t (minimum_pos (by norm_num) (by norm_num)) (maximum_pos ..) pw pl s).2 l)

theorem Calibration.price (h : Calibration (calibrated z) q η Rₘ C)
    (a : Valid r R 1 32 28.8 M (J.input S)) (p : 0 < r) (rr : r < R)
    (s : maximum 32 28.8 M * r ≤ η) :
    Fits (calibrated z) q (reference J r S) r (sufficient M η / 2) := by
  let w := sufficient M η / 2
  have pw := half_pos (h.sufficient_pos M)
  have e : w/(w/r) = r := by have d : 0 < w := pw; field_simp
  have b := h.thin (J:=J) (S:=S) (R:=R) (M:=M) (w:=w) (L:=w/r)
    (by rw [e]; exact a) pw (div_pos pw p) (by rwa [e]) (by rwa [e]) le_rfl
  rwa [e] at b

/-- The exact threshold lies in the *open* positive half-line on the
actual geometry. Momentum reversal improves the classical sufficient
thickness by at least a factor of two, at fixed reference radius. -/
theorem Calibration.improve (h : Calibration (calibrated z) q η Rₘ C)
    (a : Valid r R 1 32 28.8 M (J.input S)) (p : 0 < r) (rr : r < R)
    (s : maximum 32 28.8 M * r ≤ η) :
    threshold J z q r S ∈ Ioc (0:ℝ) (sufficient M η / 2) := by
  have b := h.price a p rr s
  have k := half_pos (h.sufficient_pos M)
  exact ⟨positive b p k h.charge a rr (s.trans h.small),(b.bounds p k).2⟩

theorem Calibration.test (h : Calibration (calibrated z) q η Rₘ C)
    (a : Valid (w/L) R 1 32 28.8 M (J.input S))
    (pw : 0 < w) (pl : 0 < L) (rr : w/L < R)
    (s : maximum 32 28.8 M * (w/L) ≤ η) :
    (∀ p, 0 ≤ Matched.launch z q (J.state w L S) p) ↔ threshold J z q (w/L) S ≤ w := by
  have p := div_pos pw pl
  exact (sign_iff z q pw pl a).trans
    ((h.price a p rr s).iff p (half_pos (h.sufficient_pos M)) pw.le)

end Width

end WallPhysical
end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
