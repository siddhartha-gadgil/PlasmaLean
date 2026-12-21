/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularShellTravel

/-! # Small displacement after sweeping a nearby section curve -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow
open Set Filter Topology Fields MeasureTheory Real
open scoped Interval
open PolynomialField Vacuum Design.RationalStellarator Real Rotation
open Harmonic Axis Control Forms Contract CircleEquation
open PlasmaLean.Circular.CoilControl.Newton

namespace Persist
open Metric

variable {p : Poly} {F : Flow p (2*π)} {R z : ℝ → ℝ → ℝ} {ι : ℝ}
  {V : Set Space} {B : Space → Space} {σ c ω : ℝ} {S : Set Plane}
  {Y : ℝ → Plane} (d : SectionWitness F R z ι)

def sweepR (B : Space → Space) (Z : ℝ → Plane) (ω : ℝ) (k : ℤ) :=
  fun x t => 1+(suspend (track B) Z (ω/(2*π)) (k*t-x) t).1

def sweepZ (B : Space → Space) (Z : ℝ → Plane) (ω : ℝ) (k : ℤ) :=
  fun x t => (suspend (track B) Z (ω/(2*π)) (k*t-x) t).2

theorem sweep_close {Ω δ : ℝ} (cy : ContDiff ℝ 1 Y)
    (sy : Sweep (track B) (d.chart.C ∘ Y) (Ω/(2*π)) B) (iy : ∀ t, Y t ∈ strip d)
    (ty : SweptTorus V B (d.chart.C ∘ Y) Ω d.k) (pd : 0 < δ) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ {ω : ℝ} {Z : ℝ → Plane}, |ω-Ω| < ε →
      ContDiff ℝ 1 Z → (∀ t, dist (Z t) (Y t) < ε ∧ dist (deriv Z t) (deriv Y t) < ε) →
      Sweep (track B) (d.chart.C ∘ Z) (ω/(2*π)) B → (∀ t, Z t ∈ strip d) →
      SweptTorus V B (d.chart.C ∘ Z) ω d.k →
      C1Move (sweptMap B (d.chart.C ∘ Y) Ω d.k) (sweptMap B (d.chart.C ∘ Z) ω d.k) δ := by
  obtain ⟨ε,pe,sm⟩ := time_close cy (isCompact_Icc.prod isCompact_Icc)
    (travel_regular d sy iy) pd
  refine ⟨ε,pe,?_⟩
  intro ω Z near cz small sz iz tz
  apply move_box ty.2.2.2.2.1 tz.2.2.2.2.1
  intro q hq
  have hy := swept_chart d sy hq
  have hz := swept_chart d sz hq
  change ‖sweptMap B (d.chart.C ∘ Z) ω d.k q - sweptMap B (d.chart.C ∘ Y) Ω d.k q‖ ≤ δ ∧
    ‖fderiv ℝ (sweptMap B (d.chart.C ∘ Z) ω d.k) q -
      fderiv ℝ (sweptMap B (d.chart.C ∘ Y) Ω d.k) q‖ ≤ δ
  rw [hy.eq_of_nhds,hz.eq_of_nhds,hy.fderiv_eq,hz.fderiv_eq]
  exact sm near cz small (travel_regular d sz iz) q hq

end Persist

end PlasmaLean.Circular.Construction.Flow
