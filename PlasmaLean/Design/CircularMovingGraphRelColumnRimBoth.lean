/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelColumnRimJump

/-! # Spatial and radial cutoffs in the two-point entropy estimate -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Column.Change.Rim
open Fields MeasureTheory Set Filter Topology Metric Real Planar
open scoped RealInnerProductSpace ContDiff
open Rel.Kernel Rel.Kernel.Local Rel.Kernel.Local.Reaction Flight Flight.Species
open Absorption Radial

variable {η ε P A C z L M : ℝ} {v u : ℝ → ℝ} {F : Y → ℝ}

def factor (M P C A : ℝ) := extra M P C A + 2*C*A*(2*P+1) + 2*P

theorem factor_pos (m : 0 ≤ M) (p : 1 ≤ P) (c : 0 ≤ C) (a : 0 ≤ A) :
    0 ≤ factor M P C A := by have := extra_pos m p c a; unfold factor; positivity

theorem both (f : Variation.Slot L M F) (h : 0 < η) (s : η < 1)
    (p : 1 ≤ P) (wide : L+1 ≤ P) (k : 1/η ≤ z)
    (c : 0 ≤ C) (a : Slope C) (d : Cost ε P u) (w : ∀ r : ℝ, 0 < r → v r = u r*r)
    (α : ℝ) {x : Y × Y} (q : ‖x.2-x.1‖ ≤ η) {y : Y} (b : ‖y‖ ≤ A) :
    let J := factor M P C A * Radial.envelope P (2*η) u x.1
    let χ := ringCut z P (2*η)
    |fderiv ℝ χ x.1 y| * Variation.base v x.1 *
      phi (Multiplier.depth α η x.1) (increment η F x) ≤ J ∧
    χ x.1 * Variation.base v x.1 ≤ J := by
  intro J χ
  have m := f.nonneg
  have t := (norm_nonneg _).trans b
  have r : 1 ≤ z := ((one_le_div h).mpr s.le).trans k
  have H : 0 < 2*η := by positivity
  have e := cover_pos d H x.1.2
  have j := d.pos _ (norm_nonneg x.1.2)
  have o := beta_pos x.1.1
  have pj : 0 ≤ J := mul_nonneg (factor_pos m p c t) (mul_nonneg o.le e)
  by_cases g : 2*η ≤ ‖x.1.2‖ ∧ ‖x.1.2‖ ≤ 2*P
  · have u0 := w _ (H.trans_le g.1)
    have xx := extra_pos m p c t
    constructor
    · have i := shifted f h s p wide k c a d q g.2 b
      have n := slope_cover d r p H c a t x.1 y b
      unfold Variation.base J Radial.envelope χ
      rw [u0]
      let D := increment η F x
      let B := |fderiv ℝ (ringCut z P (2*η)) x.1 y|
      let Φ := phi (Multiplier.depth α η x.1) D
      calc
        _ = beta x.1.1 * ((B*u ‖x.1.2‖)*(‖x.1.2‖*Φ)) := by unfold B Φ D; ring
        _ ≤ beta x.1.1 * ((B*u ‖x.1.2‖)*(‖x.1.2‖*|D|+(2*P+1))) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
            (phi_radial α h p g.1 g.2 D) (mul_nonneg (abs_nonneg _) j)) o.le
        _ ≤ _ := by
          rw [mul_add (B*_)]
          refine (mul_le_mul_of_nonneg_left
            (add_le_add i (mul_le_mul_of_nonneg_right n (by positivity : 0 ≤ 2*P+1))) o.le).trans ?_
          unfold factor
          linarith only [show 0 ≤ 2*P*(beta x.1.1 * cover P (2*η) u x.1.2) by positivity]
    unfold Variation.base J Radial.envelope χ
    rw [u0]
    have vf := mul_le_mul (value_cover d p H z x.1) g.2 (norm_nonneg _) e
    have ab : 2*P ≤ factor M P C A := le_add_of_nonneg_left (by positivity)
    exact (le_of_eq (show _ = beta x.1.1 * ((ringCut z P (2*η) x.1 * u ‖x.1.2‖) * ‖x.1.2‖)
      by ring)).trans ((mul_le_mul_of_nonneg_left vf o.le).trans
        (by rw [mul_comm (factor _ _ _ _),mul_assoc]; gcongr))
  have j0 : χ =ᶠ[𝓝 x.1] fun _ => 0 := by
    rcases not_and_or.mp g with l|l
    · exact (near H (lt_of_not_ge l)).mono fun a ha => by simp [χ,ringCut,ha]
    exact (far (zero_lt_one.trans_le p) (lt_of_not_ge l)).mono fun a ha => by simp [χ,ringCut,ha]
  rw [j0.fderiv_eq,j0.eq_of_nhds]
  simpa using pj

end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Column.Change.Rim
