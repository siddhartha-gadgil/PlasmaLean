/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularGapSeparate
public import PlasmaLean.Design.CircularMovingPencil
public import PlasmaLean.Design.CircularTiltDistinct

/-! # Selecting a period zero by separate slopes -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.CoilControl
open Set Filter Topology Fields MeasureTheory Real
open scoped ContDiff Interval NNReal

open Metric

def SlopeBounds (m M : ℝ) (f : ℝ → ℝ) (s : Set ℝ) :=
  ∀ x ∈ s, ∀ y ∈ s, y < x → m*(x-y) ≤ f x-f y ∧ f x-f y ≤ M*(x-y)

theorem SlopeBounds.normalize {m M A k : ℝ} {f : ℝ → ℝ} {s : Set ℝ}
    (h : SlopeBounds m M f s) (pa : 0 < A) (lo : 1-k ≤ A*m) (hi : A*M ≤ 1+k) :
    SlopeBand k (fun x => A*f x) s := by
  intro x hx y hy e
  rcases e.eq_or_lt with rfl|lt
  · simp
  obtain ⟨d,u⟩ := h x hx y hy lt
  rw [← mul_sub]
  constructor
  · exact (mul_le_mul_of_nonneg_right lo (sub_nonneg.mpr lt.le)).trans
      (by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left d pa.le)
  exact (mul_le_mul_of_nonneg_left u pa.le).trans
    (by rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right hi (sub_nonneg.mpr lt.le))

def PencilFamily (D C m M : ℝ) (B : ℝ → ℝ) (s : Set ℝ) :=
  ∀ x ∈ s, ∀ y ∈ s, y < x → x-y ≤ D ∧
    ∃ (F : ℂ → ℂ) (a : ℂ) (v : ℝ), m ≤ v ∧ v ≤ M ∧
      (F 1).re = B y ∧ (F (1+(((x-y)/D : ℝ):ℂ))).re = B x ∧
      DifferentiableOn ℂ F (ball 0 4) ∧
      ∀ z ∈ ball (0:ℂ) 4, ‖F z - (a+(z-1)*((-(D*v):ℝ):ℂ))‖ ≤ C*D^2

theorem PencilFamily.decreasing {D C m M : ℝ} {B : ℝ → ℝ} {s : Set ℝ}
    (h : PencilFamily D C m M B s) (p : 0 < D) :
    SlopeBounds (m-C*D) (M+C*D) (fun x => -B x) s := by
  intro x hx y hy lt
  obtain ⟨le,F,a,v,mv,vm,e,f,hol,bd⟩ := h x hx y hy lt
  have q := (Complex.abs_re_le_norm _).trans (Newton.pencil_compare p (sub_pos.mpr lt) le hol bd)
  rw [Complex.sub_re,Complex.sub_re,f,e,← Complex.ofReal_mul,Complex.ofReal_re,
    show (x-y)/D * -(D*v) = -((x-y)*v) by field_simp,abs_le] at q
  constructor <;> linarith [mul_le_mul_of_nonneg_left mv (sub_nonneg.mpr lt.le),
    mul_le_mul_of_nonneg_left vm (sub_nonneg.mpr lt.le)]

theorem graph_increasing {l L m M : ℝ} {B : ℝ → ℝ} {s : Set ℝ}
    (hl : 0 < l) (hL : 0 < L) (hm : 0 < m) (hM : 0 < M)
    {H V : ℝ × ℝ → ℝ → ℝ} (G : ∀ x ∈ s, TiltGraph H V l L x (B x))
    (curv : ∀ x (hx : x ∈ s) y (hy : y ∈ s), x < y →
      TiltGraph.Curvature (G x hx) (G y hy) m M) :
    SlopeBounds (1/(M*L^2)) (1/(m*l^2)) B s :=
  fun x hx y hy lt => (G y hy).slope (G x hx) hl hL hm hM (curv y hy x hx lt) lt

end PlasmaLean.Circular.CoilControl
