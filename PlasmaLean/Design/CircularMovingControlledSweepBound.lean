/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingControlledAchieved

/-! # Complex sweeps of a phase-normalized strip family -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow
open Set Filter Topology Fields MeasureTheory Real
open scoped Interval
open PolynomialField Vacuum Design.RationalStellarator Real Rotation
open Harmonic Axis Control Forms Contract CircleEquation
open PlasmaLean.Circular.CoilControl.Newton

namespace Persist
open Metric PhaseData Stress

variable {p : Poly} {F : Flow p (2*π)} {R z : ℝ → ℝ → ℝ} {ι : ℝ}
  {V : Set Space} {B : Space → Space} {σ c τ β x : ℝ}
  {f : ℝ → ℝ} {r : ℝ} {H : ℝ ≃o ℝ} {d : SectionWitness F R z ι}

open CoilControl

open RotationSeries

open PlasmaLean.Circular.Construction.Flow.Cauchy


def SweepBound {E : Type} [NormedAddCommGroup E] (W : Set ℝ) (U : Set Angles)
    (M : ℝ) (G : ℝ → Angles → E) :=
  0 ≤ M ∧ (∀ y ∈ W, ∀ z ∈ U, ‖G y z‖ ≤ M) ∧
  ∀ y ∈ W, ∀ x ∈ W, ∀ z ∈ U, ‖G y z - G x z‖ ≤ M*|y-x|

namespace SweepBound
variable {M N : ℝ}
variable {W : Set ℝ} {U S : Set Angles}
  {E : Type} [NormedAddCommGroup E] {G : ℝ → Angles → E}
  {A B : ℝ → Angular}

theorem mono (a : SweepBound W U M G) (sub : S ⊆ U) : SweepBound W S M G := by
  obtain ⟨p,h,k⟩ := a
  exact ⟨p,fun y hy z hz => h y hy z (sub hz),
    fun y hy x hx z hz => k y hy x hx z (sub hz)⟩

theorem axis [NormedSpace ℂ E] [CompleteSpace E] (a : SweepBound W U M G)
    (hol : ∀ y ∈ W, AnalyticOnNhd ℂ (G y) U)
    {r : ℝ} (pr : 0 < r) (sub : ∀ z ∈ S, ball z r ⊆ U) (v : Angles) :
    SweepBound W S (2*M/(r/2)*‖v‖) (fun y z => fderiv ℂ (G y) z v) := by
  obtain ⟨p,h,k⟩ := a
  have bd {F : Angles → E} {z : Angles} (hz : z ∈ S) {C : ℝ} (f : AnalyticOnNhd ℂ F U)
      (b : ∀ t ∈ U, ‖F t‖ ≤ C) : ‖fderiv ℂ F z v‖ ≤ 2*C/(r/2)*‖v‖ := by
    refine ((fderiv ℂ F z).le_opNorm v).trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
    exact ball_derivative (half_pos pr) (fun t ht => f t (sub z hz ht))
      (fun t ht => b t (sub z hz ht)) (mem_ball_self (by linarith : 0 < r-r/2))
  refine ⟨by positivity,fun y hy z hz => bd hz (hol y hy) (h y hy),?_⟩
  intro y hy x hx z hz
  have m := sub z hz (mem_ball_self pr)
  have est := bd (F := G y - G x) hz
    (fun t ht => (hol y hy t ht).sub (hol x hx t ht)) (k y hy x hx)
  rw [fderiv_sub (hol y hy z m).differentiableAt (hol x hx z m).differentiableAt,
    sub_apply] at est
  exact est.trans_eq (by ring)

theorem component {K : ℝ → Angles → Vector3} (a : SweepBound W U M K) (j : Fin 3) :
    SweepBound W U M (fun y z => K y z j) := by
  obtain ⟨p,h,k⟩ := a
  exact ⟨p,fun y hy z hz => (norm_le_pi_norm _ j).trans (h y hy z hz),
    fun y hy x hx z hz => (norm_le_pi_norm (K y z - K x z) j).trans (k y hy x hx z hz)⟩

theorem add (a : SweepBound W U M A) (b : SweepBound W U N B) :
    SweepBound W U (M+N) (fun y z => A y z+B y z) := by
  obtain ⟨p,h,k⟩ := a
  obtain ⟨q,g,l⟩ := b
  refine ⟨by positivity,fun y hy z hz => (norm_add_le _ _).trans
    (add_le_add (h y hy z hz) (g y hy z hz)),?_⟩
  intro y hy x hx z hz
  rw [add_sub_add_comm,add_mul]
  exact (norm_add_le _ _).trans (add_le_add (k y hy x hx z hz) (l y hy x hx z hz))

theorem neg (a : SweepBound W U M A) : SweepBound W U M (fun y z => -A y z) := by
  obtain ⟨p,h,k⟩ := a
  exact ⟨p,fun y hy z hz => by simpa using h y hy z hz,
    fun y hy x hx z hz => by rw [← neg_sub_neg,neg_neg,neg_neg,norm_sub_rev]; exact k y hy x hx z hz⟩

theorem mul (a : SweepBound W U M A) (b : SweepBound W U N B) :
    SweepBound W U (2*M*N) (fun y z => A y z*B y z) := by
  obtain ⟨p,h,k⟩ := a
  obtain ⟨q,g,l⟩ := b
  refine ⟨by positivity,?_,?_⟩
  · intro y hy z hz
    rw [norm_mul]
    exact (mul_le_mul (h y hy z hz) (g y hy z hz) (norm_nonneg _) p).trans (by nlinarith)
  intro y hy x hx z hz
  rw [show A y z * B y z - A x z * B x z =
    (A y z - A x z)*B y z + A x z*(B y z-B x z) by ring]
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul,norm_mul]
  refine (add_le_add (mul_le_mul (k y hy x hx z hz) (g y hy z hz) (norm_nonneg _) (by positivity))
    (mul_le_mul (h x hx z hz) (l y hy x hx z hz) (norm_nonneg _) p)).trans_eq (by ring)

theorem inv (a : SweepBound W U M A) {c : ℝ} (pc : 0 < c)
    (low : ∀ y ∈ W, ∀ z ∈ U, c ≤ ‖A y z‖) :
    SweepBound W U (max c⁻¹ (c⁻¹*M*c⁻¹)) (fun y z => (A y z)⁻¹) := by
  obtain ⟨p,_,k⟩ := a
  have b (y) (hy : y ∈ W) (z) (hz : z ∈ U) : ‖(A y z)⁻¹‖ ≤ c⁻¹ := by
    rw [norm_inv]; exact inv_anti₀ pc (low y hy z hz)
  refine ⟨by positivity,
    fun y hy z hz => (b y hy z hz).trans (le_max_left _ _),?_⟩
  intro y hy x hx z hz
  have ny := norm_pos_iff.mp (pc.trans_le (low y hy z hz))
  have nx := norm_pos_iff.mp (pc.trans_le (low x hx z hz))
  rw [show (A y z)⁻¹ - (A x z)⁻¹ = (A y z)⁻¹*(A x z-A y z)*(A x z)⁻¹ by field_simp,
    norm_mul,norm_mul,norm_sub_rev (A x z)]
  apply le_trans _ (mul_le_mul_of_nonneg_right (le_max_right _ _) (abs_nonneg _))
  exact (mul_le_mul (mul_le_mul (b y hy z hz) (k y hy x hx z hz)
    (norm_nonneg _) (by positivity)) (b x hx z hz) (norm_nonneg _) (by positivity)).trans_eq (by ring)

theorem lip (a : SweepBound W U M G) : SweepLip W U G := ⟨M,a⟩

theorem raise (a : SweepBound W U M G) (le : M ≤ N) : SweepBound W U N G :=
  ⟨a.1.trans le,fun y hy z hz => (a.2.1 y hy z hz).trans le,
    fun y hy x hx z hz => (a.2.2 y hy x hx z hz).trans (mul_le_mul_of_nonneg_right le (abs_nonneg _))⟩

def dotBound (M N : ℝ) := 2*M*N + 2*M*N + 2*M*N

theorem dot {K L : ℝ → Angles → Vector3} (a : SweepBound W U M K) (b : SweepBound W U N L) :
    SweepBound W U (dotBound M N) (fun y z => dot3 (K y z) (L y z)) :=
  (((a.component 0).mul (b.component 0)).add ((a.component 1).mul (b.component 1))).add
    ((a.component 2).mul (b.component 2))

end SweepBound

end Persist
end PlasmaLean.Circular.Construction.Flow
