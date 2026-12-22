/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularWallProbeCost

/-! # The full vacuum directional estimate with uniform constants -/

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

theorem test_restrict {A : Space → Space} (c : ClosedTest univ A) (D : Set Space) :
    ClosedTest D A := by
  obtain ⟨U,o,s,a,b⟩ := c
  exact ⟨U,o,(subset_univ _).trans s,a,b⟩

namespace CurvedFace

theorem vacuum_direction (i : CurvedFace) :
    ∃ d C : ℝ, 0 < d ∧ 0 < C ∧
    ∀ (h : ℝ), 0 < h → h < d → ∀ D ⊆ i.tube '' cutBox h, IsCompact D →
    ∀ (v : ShellL2 D) (L : ℝ), 0 < L → ∀ Φ : ℝ → Space ≃ₜ Space, SmoothPath Φ →
    i.Action D v (L • i.Y) Φ →
    DensityFlux (i.density (i.normalSpeed Φ)) i.toTestFace.map (i.Y ∘ i.toTestFace.map)
      C (normalizeCost L (‖v‖^2)) 0 h := by
  obtain ⟨d,B,pd,pb,get⟩ := i.probe_cost
  let c := ((2*π)⁻¹)^2
  have pc : 0 < c := by unfold c; positivity
  refine ⟨d,2*c*B,pd,by positivity,?_⟩
  intro h ph hd D sub cp v L pl Φ m act U du F a per
  have pr := get h ph hd D sub F a.contDiff per
  let I := ∫ r in (0:ℝ)..h, cylinderFirst F r
  have scalar (R : ℂ →L[ℝ] ℝ) (le : ‖R‖ ≤ 1) :
      ∃ A, ClosedTest (range i.toTestFace.map) A ∧
        (∀ q, inner ℝ (i.Y (i.toTestFace.map q)) (A (i.toTestFace.map q)) =
          R (faceDir U (F 0) q)) ∧ (i.response Φ L A)^2 ≤ ‖v‖^2 * (B * I) := by
    obtain ⟨A,t,e,b⟩ := pr R le
    refine ⟨A,test_restrict t _,?_,?_⟩
    · intro q
      have eq := e q (U q)
      rw [du] at eq
      exact eq
    · unfold response
      rw [← act A (test_restrict t D)]
      exact (shell_test_bound v ((test_restrict t D).mem cp)).trans
        (mul_le_mul_of_nonneg_left b (sq_nonneg _))
  obtain ⟨A,ta,ea,xa⟩ := scalar Complex.reCLM (ContinuousLinearMap.opNorm_le_bound _ zero_le_one (fun z => by simpa using Complex.abs_re_le_norm z))
  obtain ⟨B',tb,eb,xb⟩ := scalar Complex.imCLM (ContinuousLinearMap.opNorm_le_bound _ zero_le_one (fun z => by simpa using Complex.abs_im_le_norm z))
  have eq := i.complex_action m (G := faceDir U (F 0)) ta tb
    (fun q => by rw [ea,eb]; exact (Complex.re_add_im _).symm) L
  rw [zero_mul,add_zero]
  change ‖i.observe Φ (faceDir U (F 0))‖^2 ≤ 2*c*B * (c * ‖v‖^2 / L^2 * I)
  apply le_of_mul_le_mul_left _ (sq_pos_of_pos pl)
  rw [eq]
  apply (mul_le_mul_of_nonneg_left (add_le_add xa xb) (sq_nonneg c)).trans
  exact le_of_eq (by field_simp; ring)

end CurvedFace

end Persist

end PlasmaLean.Circular.Construction.Flow
