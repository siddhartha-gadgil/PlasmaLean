/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedWallPhysicalFastColdAllowance

/-! # Sufficiency for the very same corrected launch and phase cap -/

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

variable {A B δ : ℝ} {b : Family J x q M 10}

theorem Fixed.stress_bound (f : Fixed b W D δ) (t : r ∈ Ioc (0:ℝ) δ) :
    Correction J r M (D r) := by
  obtain ⟨h,⟨g⟩⟩ := f.endpoint t
  have p := h.1
  have pr := t.1
  have l := g.stress
  rwa [show threshold J x q r (D r) / (threshold J x q r (D r) / r) = r from
    by field_simp] at l

theorem Fixed.no_negative (f : Fixed b W D δ) (q₀ : 0 < q)
    (h : Scale cold C) (p : ElectronRadius x R) (e : C < A)
    (k : 0 < B) (m : ∀ᵐ y ∂sheets v, ‖u.weight y‖ ≤ B) :
    ∃ ε ∈ Ioc (0:ℝ) δ, ∀ {w Λ : ℝ}, 0 < w → 0 < Λ → w/Λ ≤ ε →
      current_width R A B q ≤ w →
      ∀ z, 0 ≤ launch x q (J.state w Λ (D (w/Λ))) z := by
  obtain ⟨η,l,g⟩ := p.allowance q₀
  obtain ⟨a,d,i⟩ := h.current_bound J k.le m e
  have n : 0 < 1 + |M| := by positivity
  refine ⟨min δ (min a (η/(1+|M|))),⟨lt_min f.radius.1 (lt_min d (by positivity)),
    min_le_left _ _⟩,?_⟩
  intro w Λ pw pl small cost z
  obtain ⟨o,j,t⟩ := (show w/Λ ≤ δ ∧ w/Λ ≤ a ∧ w/Λ ≤ η/(1+|M|) from by
    simpa only [le_min_iff] using small)
  have r := div_pos pw pl
  have pr : 0 < R := (by norm_num : (0:ℝ) < 100).trans_le p.1
  let S := D (w/Λ)
  have z₀ : M * (w/Λ) ≤ η :=
    (mul_le_mul_of_nonneg_right (show M ≤ 1+|M| by linarith [le_abs_self M]) r.le).trans
      ((le_div_iff₀' n).mp t)
  apply g (l:=(J.state w Λ S).scale z.1) (P:=(J.state w Λ S).pressure z.1)
    (j:=(J.state w Λ S).current z.1) (s:=(J.state w Λ S).stress z.1)
    (cold_range (Mollifier.range pw _ _)) _ _
    (launch_budget J z.1 pw pl q₀ pr.le cost (i _ ⟨r,j⟩ _) S) z.2
  · rw [LaunchStress.pressure_identification J S pl]
    exact pressure_nonneg J r _
  intro v
  rw [LaunchStress.pressure_identification J S pl]
  exact ((f.stress_bound ⟨r,o⟩).bound _ _).trans
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right z₀
      (pressure_nonneg J r _)) (sq_nonneg _))

end Width

end WallPhysical
end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
