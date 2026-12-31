/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedWallPhysicalFastColdSheet

/-! # No simultaneous contribution from the two faces -/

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

open Forms
variable {g : ℝ → ℝ} {B : ℝ}

theorem one_sheet (u : Traces v) :
    ∃ δ > (0:ℝ), ∀ r ∈ Ioc (0:ℝ) δ, ∀ z : Space,
      mass r (sheets v) z = mass r (areaMeasure (innerFace v)) z ∨
      mass r (sheets v) z = mass r (areaMeasure (outerFace v)) z := by
  obtain ⟨δ,p,g⟩ := v.v.dom.ci.exists_cthickening_subset_open v.v.dom.oo v.v.nested
  refine ⟨δ/2,half_pos p,?_⟩
  intro r h z
  have a : mass r (sheets v) z =
      mass r (areaMeasure (innerFace v)) z + mass r (areaMeasure (outerFace v)) z :=
    integral_add_measure
      (integrable_shift (Mollifier.smooth r).continuous (Mollifier.compact h.1) z)
      (integrable_shift (Mollifier.smooth r).continuous (Mollifier.compact h.1) z)
  by_cases l : ∃ y ∈ frontier (inside v), y ∈ ball z r
  · obtain ⟨y,k,i⟩ := l
    have q : mass r (areaMeasure (outerFace v)) z = 0 := by
      refine no_sheet u.last h.1 ?_
      intro w f m
      have j : dist w y < δ := (dist_triangle w z y).trans_lt (by
        rw [dist_comm z y]
        linarith only [mem_ball.mp i,mem_ball.mp m,h.2])
      have d := g (thickening_subset_cthickening _ _
        (ball_subset_thickening (frontier_subset_closure k) δ (mem_ball.mpr j)))
      exact f.2 (v.v.dom.oo.interior_eq.symm ▸ d)
    exact Or.inl (by rw [a,q,add_zero])
  exact Or.inr (by rw [a,no_sheet u.first h.1 (fun y k i => l ⟨y,k,i⟩),zero_add])

theorem Scale.sheets_bound (h : Scale g C) (u : Traces v) (e : C < B) :
    ∃ δ > (0:ℝ), ∀ r ∈ Ioc (0:ℝ) δ, ∀ z : Space,
      g (fraction r (outsideRegion v) z) * (r * mass r (sheets v) z) ≤
        B * fraction r (outsideRegion v) z := by
  have pc := h.pos
  have pb := pc.trans e
  have t : C/B < 1 := (div_lt_one pb).mpr e
  obtain ⟨i,pi,a⟩ := reverse_sheet u.first t
  obtain ⟨o,po,d⟩ := reverse_sheet u.last t
  obtain ⟨w,pw,k⟩ := one_sheet u
  refine ⟨min i (min o w),lt_min pi (lt_min po pw),?_⟩
  intro r hr z
  obtain ⟨ri,ro,rw⟩ := (show r ≤ i ∧ r ≤ o ∧ r ≤ w from by simpa only [le_min_iff] using hr.2)
  let θ := fraction r (outsideRegion v) z
  have j : θ ∈ Icc (0:ℝ) 1 := Mollifier.range hr.1 _ _
  have l {O : Set Space} (b : Surface O) (m : fraction r O z ≤ θ)
      (c : C/B * mass r (areaMeasure b) z ≤ ‖_root_.gradient (fraction r O) z‖) :
      g θ * (r * mass r (areaMeasure b) z) ≤ B * θ := by
    apply le_of_mul_le_mul_left _ (div_pos pc pb)
    rw [show C/B * (g θ * (r * mass r (areaMeasure b) z)) =
        g θ * (r * (C/B * mass r (areaMeasure b) z)) from by ring,
      show C/B*(B*θ) = C*θ from by field_simp]
    exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left c hr.1.le)
      (h.bounds j).1.le).trans (h.gradient b.regular.bd hr.1 j m)
  rcases k r ⟨hr.1,rw⟩ z with j₁|j₁
  · rw [j₁]
    exact l (innerFace v) (fraction_le v.v.dom.nested hr.1 _) (a r ⟨hr.1,ri⟩ z)
  rw [j₁]
  exact l (outerFace v) le_rfl (d r ⟨hr.1,ro⟩ z)

end Width

end WallPhysical
end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
