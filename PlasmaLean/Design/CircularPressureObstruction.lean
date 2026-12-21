/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularBalancedTraces

/-! # Why changing only the field amplitudes cannot support a pressure step -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow
open PolynomialField Vacuum Design.RationalStellarator Real Rotation
open Set Harmonic Axis Filter MeasureTheory Control
open scoped Topology

variable {p : Poly}

open Fields Forms Contract
open scoped RealInnerProductSpace

open PhaseData

theorem mirror_gap (hh : IsHarmonic p) (hp : Seed.Fits p) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ {R z : ℝ → ℝ → ℝ} {ι : ℝ}, IrrationalTorus p R z ι →
      (∀ q, torusRadius R z q < ε) →
      ‖target p (torusMap R z (0,0))‖ < ‖target p (torusMap R z (0,π))‖ := by
  have vb : VacuumField domain (target p) := PolynomialField.toroidal_vacuum 2 p hh
  have near (t : ℝ) := Metric.continuousAt_iff.mp
    ((vb.contDiffOn.continuousOn.continuousAt (vb.isOpen.mem_nhds (circle_mem t))).norm)
    1 one_pos
  obtain ⟨a,ap,ha⟩ := near 0
  obtain ⟨b,bp,hb⟩ := near π
  refine ⟨min a b,lt_min ap bp,?_⟩
  intro R z ι h small
  have dist_eq (t : ℝ) : dist (torusMap R z (0,t)) (circle t) = torusRadius R z (0,t) := by
    rw [← Real.sqrt_sq dist_nonneg]
    have e : torusMap R z (0,t) = position t (R 0 t-1) (z 0 t) := by
      simpa [torusMap] using cyl_position t (R 0 t-1,z 0 t)
    unfold torusRadius
    rw [e,axis_dist_sq t t (R 0 t-1,z 0 t),axis_distance t (R 0 t-1,z 0 t)
      (by simpa using (h.2.1 1 one_pos).R_pos 0 t)]
    simp
  have lo := ha (by rw [dist_eq]; exact (lt_min_iff.mp (small (0,0))).1 :
    dist (torusMap R z (0,0)) (circle 0) < a)
  have hi := hb (by rw [dist_eq]; exact (lt_min_iff.mp (small (0,π))).2 :
    dist (torusMap R z (0,π)) (circle π) < b)
  simp only [Real.dist_eq,axis_strength hp,cos_zero,cos_pi,abs_lt] at lo hi
  linarith

def NoRescaling (p : Poly) (R z : ℝ → ℝ → ℝ) : Prop :=
  ∀ μ pi po a b : ℝ, 0 < μ →
    (∀ q, pi + ‖a • target p (torusMap R z q)‖^2 / (2*μ) =
      po + ‖b • target p (torusMap R z q)‖^2 / (2*μ)) → pi = po

theorem no_rescaling {R z : ℝ → ℝ → ℝ}
    (gap : ‖target p (torusMap R z (0,0))‖ < ‖target p (torusMap R z (0,π))‖) :
    NoRescaling p R z := by
  intro μ pi po a b hp eq
  have e (q : ℝ × ℝ) : (a^2-b^2)*‖target p (torusMap R z q)‖^2 = (po-pi)*(2*μ) := by
    have t := eq q
    simp only [norm_smul,Real.norm_eq_abs,mul_pow,sq_abs] at t
    field_simp at t
    linarith
  have diff := (e (0,0)).trans (e (0,π)).symm
  have zero := (mul_eq_mul_left_iff.mp diff).resolve_left (sq_lt_sq' (by
    linarith [norm_nonneg (target p (torusMap R z (0,0)))]) gap).ne
  have t := e (0,0)
  rw [zero,zero_mul] at t
  exact (sub_eq_zero.mp ((mul_eq_zero.mp t.symm).resolve_right (by positivity))).symm

end PlasmaLean.Circular.Construction.Flow
