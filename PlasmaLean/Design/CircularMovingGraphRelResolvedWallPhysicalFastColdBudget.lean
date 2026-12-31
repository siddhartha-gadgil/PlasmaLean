/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedWallPhysicalFastColdMargin

/-! # A finite-scale launch test with no implicit positivity tolerance -/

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

open InnerProductSpace Mollifier.Residual

variable {G δ : ℝ} {b : Family J x q M 10}

/-- A direct nonnegativity test at the specified radius. There is no
small-relative-radius quantifier in this statement. The independent
force-balance problem enters through its actual relative stress bound. -/
theorem CurrentPrice.sign (j : CurrentPrice J cold (w/Λ) G)
    (h : ElectronRadius x R) (a : 0 < q) (pw : 0 < w) (pl : 0 < Λ)
    (s : Correction J (w/Λ) M S)
    (t : M*(w/Λ) ≤ 1/128) (e : 2*R*G / q ≤ w) :
    ∀ z, 0 ≤ launch x q (J.state w Λ S) z := by
  have c : 0 ≤ R := (by norm_num : (0:ℝ) ≤ 100).trans h.1
  have d : current_width R G 28.8 q ≤ w := by
    rwa [current_width,mul_div_cancel_right₀ _ (by norm_num : (28.8:ℝ) ≠ 0)]
  have i := div_pos pw pl
  intro z
  have f := launch_budget J z.1 pw pl a c d
    (by rw [mul_div_cancel_right₀ _ (by norm_num : (28.8:ℝ) ≠ 0)]; exact j _) S
  apply h.stress_reserve a (l:=(J.state w Λ S).scale z.1)
    (s:=(J.state w Λ S).stress z.1) (cold_range (Mollifier.range pw _ _)) _ f _ z.2
  · rw [LaunchStress.pressure_identification J S pl]
    exact pressure_nonneg J i _
  intro v
  rw [LaunchStress.pressure_identification J S pl]
  exact (s.bound _ _).trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right t (pressure_nonneg J i _)) (sq_nonneg _))

/-- When the corrected family is already fitted at r this positivity
test gives actual loading with the unchanged phase cap. -/
theorem Fixed.at_price (f : Fixed b W D δ) (h : ElectronRadius x R)
    (a : 0 < q) (pw : 0 < w) (pl : 0 < Λ) (l : w/Λ ≤ δ)
    (t : M*(w/Λ) ≤ 1/128) (j : CurrentPrice J cold (w/Λ) G)
    (e : 2*R*G / q ≤ w) : Nonempty (Loaded b W D w Λ) := by
  apply f.load pw pl l
  exact (f.sign pw pl l).mp (j.sign h a pw pl (f.stress_bound ⟨div_pos pw pl,l⟩) t e)

theorem Fixed.at_ratio (f : Fixed b W D δ) (h : ElectronRadius x R)
    (a : 0 < q) (i : r ∈ Ioc (0:ℝ) δ) (t : M*r ≤ 1/128)
    (j : CurrentPrice J cold r G) (e : 0 < G) :
    threshold J x q r (D r) ≤ 2*R*G/q := by
  have l : 0 < R := (by norm_num : (0:ℝ) < 100).trans_le h.1
  let w := 2*R*G/q
  have p : 0 < w := by unfold w; positivity
  have u := i.1
  have y : w/(w/r) = r := by field_simp
  apply (f.iff i p).mp
  exact f.at_price h a p (div_pos p u) (by rw [y]; exact i.2) (by rwa [y])
    (G:=G) (by rwa [y]) le_rfl

end Width

end WallPhysical
end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
