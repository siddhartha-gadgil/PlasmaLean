/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedWallPhysicalFastColdEndpoint

/-! # An explicit sufficient width for every sufficiently small relative radius -/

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

/-- The minimum width for the actual launch is at most the explicit
current width. The balanced stress and the phase cap are unchanged. -/
theorem Fixed.price_upper (f : Fixed b W D δ) (q₀ : 0 < q)
    (h : Scale cold C) (p : ElectronRadius x R) (e : C < A)
    (k : 0 < B) (m : ∀ᵐ y ∂sheets v, ‖u.weight y‖ ≤ B) :
    ∃ ε ∈ Ioc (0:ℝ) δ, ∀ r ∈ Ioc (0:ℝ) ε,
      threshold J x q r (D r) ≤ current_width R A B q := by
  obtain ⟨ε,a,i⟩ := f.no_negative q₀ h p e k m
  refine ⟨ε,a,?_⟩
  intro r j
  have l := current_width_pos (h.pos.trans e) k q₀
    ((by norm_num : (0:ℝ) < 100).trans_le p.1)
  have t := j.1
  have u : current_width R A B q / (current_width R A B q/r) = r := by field_simp
  refine (f.test ⟨t,j.2.trans a.2⟩ l).mp ?_
  have s := i l (div_pos l t) (by rw [u]; exact j.2) le_rfl
  rwa [u] at s

theorem Fixed.width_launch (f : Fixed b W D δ) (q₀ : 0 < q)
    (h : Scale cold C) (p : ElectronRadius x R) (e : C < A)
    (k : 0 < B) (m : ∀ᵐ y ∂sheets v, ‖u.weight y‖ ≤ B) :
    ∃ ε ∈ Ioc (0:ℝ) δ, ∀ w ≥ current_width R A B q, ∀ Λ > (0:ℝ),
      w/Λ ≤ ε → Nonempty (Loaded b W D w Λ) := by
  obtain ⟨ε,a,i⟩ := f.price_upper q₀ h p e k m
  refine ⟨ε,a,?_⟩
  intro w l Λ pl s
  have pw := (current_width_pos (h.pos.trans e) k q₀
    ((by norm_num : (0:ℝ) < 100).trans_le p.1)).trans_le l
  exact f.load pw pl (s.trans a.2) ((i _ ⟨div_pos pw pl,s⟩).trans l)

end Width

end WallPhysical
end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
