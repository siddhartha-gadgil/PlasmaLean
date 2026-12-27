/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphInteriorSeeds

/-! # Simultaneous field perturbations on two protected interior collars -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow
open Set Filter Topology Fields MeasureTheory Real
open scoped Interval
open PolynomialField Vacuum Design.RationalStellarator Real Rotation
open Harmonic Axis Control Forms Contract CircleEquation
open PlasmaLean.Circular.CoilControl.Newton

open PhaseData Stress Metric Persist

namespace Persist

variable {p : Poly}

def InteriorSeed.region (s : InteriorSeed p) := thickening s.δ (range (torusMap s.R s.z))

/-- The lifted return map is analytic, preserves the magnetic area density,
has degree one, and satisfies a uniform signed twist bound on the whole band. -/
def InteriorSeed.Dynamics (s : InteriorSeed p) (B : Space → Space) : Prop :=
  VacuumField s.region B ∧
  (∀ x ∈ s.region, ‖B x - target p x‖ ≤ s.ε ∧
    ‖fderiv ℝ B x - fderiv ℝ (target p) x‖ ≤ s.ε) ∧
  (∀ x, lifted s.d (back B (2*π)) (x + ((2*π,0) : Plane)) =
    lifted s.d (back B (2*π)) x + ((2*π,0) : Plane)) ∧
  (∀ q ∈ band s.f s.r, Travels s.region B (2*π) (s.d.chart.C q) ∧
    Twists s.d (back B (2*π)) s.σ s.c q) ∧
  Preserves (band s.f s.r) (lifted s.d (back B (2*π))) (area s.d B)

private theorem unscale_error {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {l ε : ℝ} (pl : 0 < l) {x y : X} (h : ‖x - y‖ ≤ l * ε) :
    ‖l⁻¹ • x - l⁻¹ • y‖ ≤ ε := by
  rw [← smul_sub,norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr pl)]
  exact (inv_mul_le_iff₀ pl).mpr h

theorem InteriorSeed.dynamics (s : InteriorSeed p) {l : ℝ} (pl : 0 < l)
    {V : Set Space} {F : Space → Space} (vac : VacuumField V F)
    (sub : s.collar ⊆ V) (close : ∀ x ∈ s.collar, ‖F x - (l • target p) x‖ ≤ l * s.ε ∧
      ‖fderiv ℝ F x - fderiv ℝ (l • target p) x‖ ≤ l * s.ε) :
    s.Dynamics (l⁻¹ • F) := by
  have inc : s.region ⊆ s.collar := thickening_subset_cthickening _ _
  have v : VacuumField s.region (l⁻¹ • F) :=
    (vac.mono isOpen_thickening (inc.trans sub)).smul _
  have h (x) (hx : x ∈ s.region) : ‖(l⁻¹ • F) x - target p x‖ ≤ s.ε ∧
      ‖fderiv ℝ (l⁻¹ • F) x - fderiv ℝ (target p) x‖ ≤ s.ε := by
    obtain ⟨a,b⟩ := close x (inc hx)
    rw [fderiv_const_smul_field,Pi.smul_apply] at b
    rw [fderiv_const_smul_field,Pi.smul_apply,Pi.smul_apply]
    exact ⟨by simpa only [Pi.smul_apply,inv_smul_smul₀ pl.ne'] using unscale_error pl a,
      by simpa only [inv_smul_smul₀ pl.ne'] using unscale_error pl b⟩
  obtain ⟨deg,tw⟩ := s.ann.1 _ v h
  exact ⟨v,h,deg,tw,s.ann.2 _ v h⟩

/-- One tolerance on the union of the two compact collars suffices, even when
the physical domain and the core field vary together. -/
theorem interior_dynamics (i o : InteriorSeed p) {l : ℝ} (pl : 0 < l) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ {V : Set Space} {F : Space → Space}, VacuumField V F →
      i.collar ∪ o.collar ⊆ V →
      (∀ x ∈ i.collar ∪ o.collar, ‖F x - (l • target p) x‖ ≤ ε ∧
        ‖fderiv ℝ F x - fderiv ℝ (l • target p) x‖ ≤ ε) →
      i.Dynamics (l⁻¹ • F) ∧ o.Dynamics (l⁻¹ • F) := by
  refine ⟨min (l*i.ε) (l*o.ε),lt_min (mul_pos pl i.pe) (mul_pos pl o.pe),?_⟩
  intro V F vac sub close
  constructor
  · apply i.dynamics pl vac (subset_union_left.trans sub)
    intro x hx
    obtain ⟨a,b⟩ := close x (Or.inl hx)
    exact ⟨a.trans (min_le_left _ _),b.trans (min_le_left _ _)⟩
  · apply o.dynamics pl vac (subset_union_right.trans sub)
    intro x hx
    obtain ⟨a,b⟩ := close x (Or.inr hx)
    exact ⟨a.trans (min_le_right _ _),b.trans (min_le_right _ _)⟩

end Persist
end PlasmaLean.Circular.Construction.Flow
