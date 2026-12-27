/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingOrbitWords

/-! # Products at the angular half-order endpoint -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow
open Set Filter Topology Fields MeasureTheory Real
open scoped Interval
open PolynomialField Vacuum Design.RationalStellarator Real Rotation
open Harmonic Axis Control Forms Contract CircleEquation
open PlasmaLean.Circular.CoilControl.Newton

namespace Persist

open PhaseData Frequency CoilControl CoilControl.SmoothBoundary
open CurvedFace
open scoped RealInnerProductSpace
open Fields.QSRank AmbientShift
open CoilControl.Newtonian Newtonian.Smooth





open scoped fwdDiff



open scoped ContDiff


open scoped ShapeCoefficient


open AmbientShift


namespace AmbientShift


open GraphMetric
open scoped ShapeCoefficient


open scoped fwdDiff

section
variable {E F : Type*} [NormedAddCommGroup E] [NormedAddCommGroup F]
    [NormedSpace ℝ E] [NormedSpace ℝ F] {n : ℕ}

private theorem steps_product (m : ℕ) (A : ℕ → ℝ → E →L[ℝ] F) (v : ℕ → ℝ → E)
    (p : ∀ a b : ℕ, a+b=m → SquareSteps n (fun j =>
      (Δ_[dyStep j] ^[a] (A j) 0) (Δ_[dyStep j] ^[b] (v j) (a • dyStep j)))) :
    SquareSteps n (fun j => Δ_[dyStep j] ^[m] (fun t => A j t (v j t)) 0) := by
  induction m generalizing A v with
  | zero => simpa using p 0 0 rfl
  | succ m ih =>
    have x := ih A (fun j => Δ_[dyStep j] (v j)) (by
      intro a b e
      simpa only [Function.iterate_succ_apply] using p a (b+1) (by omega))
    have y := ih (fun j => Δ_[dyStep j] (A j)) (fun j t => v j (t+dyStep j)) (by
      intro a b e
      simpa only [Function.iterate_succ_apply,fwdDiff_iter_comp_add,add_smul,one_smul]
        using p (a+1) b (by omega))
    have eq (j) : Δ_[dyStep j] (fun t => A j t (v j t)) =
        (fun t => A j t (Δ_[dyStep j] (v j) t)) +
        (fun t => (Δ_[dyStep j] (A j) t) (v j (t+dyStep j))) := by
      funext t
      simp only [fwdDiff,Pi.add_apply,map_sub,sub_apply]
      abel
    simp only [Function.iterate_succ_apply,eq,fwdDiff_iter_add,Pi.add_apply]
    exact x.add y


private theorem rate_product (m : ℕ) (A : ℕ → ℝ → E →L[ℝ] F) (v : ℕ → ℝ → E)
    (p : ∀ a b : ℕ, a+b=m → StepRate n (fun j =>
      (Δ_[dyStep j] ^[a] (A j) 0) (Δ_[dyStep j] ^[b] (v j) (a • dyStep j)))) :
    StepRate n (fun j => Δ_[dyStep j] ^[m] (fun t => A j t (v j t)) 0) := by
  induction m generalizing A v with
  | zero => simpa using p 0 0 rfl
  | succ m ih =>
    have x := ih A (fun j => Δ_[dyStep j] (v j)) (by
      intro a b e
      simpa only [Function.iterate_succ_apply] using p a (b+1) (by omega))
    have y := ih (fun j => Δ_[dyStep j] (A j)) (fun j t => v j (t+dyStep j)) (by
      intro a b e
      simpa only [Function.iterate_succ_apply,fwdDiff_iter_comp_add,add_smul,one_smul]
        using p (a+1) b (by omega))
    have eq (j) : Δ_[dyStep j] (fun t => A j t (v j t)) =
        (fun t => A j t (Δ_[dyStep j] (v j) t)) +
        (fun t => (Δ_[dyStep j] (A j) t) (v j (t+dyStep j))) := by
      funext t
      simp only [fwdDiff,Pi.add_apply,map_sub,sub_apply]
      abel
    simp only [Function.iterate_succ_apply,eq,fwdDiff_iter_add,Pi.add_apply]
    exact x.add y



private theorem fixed_steps {x : ℕ → E} (h : SquareSteps n x) (L : E →L[ℝ] E) :
    SquareSteps n (fun j => L (x j)) := by
  apply (h.mul_left (‖L‖^2)).of_nonneg_of_le (fun _ => by positivity)
  intro j
  rw [mul_left_comm,← mul_pow]
  exact mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (norm_nonneg _) (L.le_opNorm _) _) (by positivity)
end

variable {U S K : Set Space} {P Q : AmbientShift} {v : gradientSpace U}
  (mu : MeasurableSet U) (inv : ∀ t, P.move t '' U = U)
include mu inv

theorem pull_integer {n k : ℕ} (h : HalfOrbit n (fun t => P.pullGradient U t v)) (hk : k ≤ n) :
    AtOrder k (fun t => P.pullGradient U t v) := by
  have sh : StencilShift (fun t => P.pullGradient U t v) := by
    intro m a
    have c : Continuous (fun t : ℝ => P.metricOperator U (-t)) :=
      (P.metricOperator_smooth U).continuous.comp continuous_neg
    obtain ⟨C,b⟩ := (isCompact_Icc : IsCompact (Icc (0:ℝ) a)).exists_bound_of_continuousOn
      (f := fun t => P.metricOperator U (-t)) c.continuousOn
    refine ⟨√C,sqrt_nonneg _,fun j l hl => ?_⟩
    rw [pull_stencil P mu inv]
    refine (pull_norm P mu inv _ _).trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
    apply Real.sqrt_le_sqrt
    apply b
    rw [nsmul_eq_mul]
    have p := dyStep_pos j
    exact ⟨by positivity,(mul_le_of_le_one_right (by positivity)
      (inv_le_one_of_one_le₀ (one_le_pow₀ (by norm_num)))).trans (by exact_mod_cast hl)⟩
  exact sh.orders (n := n) h hk

theorem product_orbit {M : ℝ → ShapeCoefficient}
    (a : GraphMetric.CollarData 14 18 U S M)
    (h : HalfOrbit 18 (fun t => P.pullGradient U t v))
    (jets : ∀ b ≤ 4, CollarJet P U S v b) :
    (∀ k ≤ 18, AtOrder k (fun t => compress U M t (P.pullGradient U t v))) ∧
      HalfOrbit 18 (fun t => compress U M t (P.pullGradient U t v)) := by
  have mixed (i b : ℕ) (hi : i ≤ 18) (hb : b ≤ 18) (hs : i+b ≤ 19) :
      StepRate (i+b) (fun j =>
        (Δ_[dyStep j] ^[i] (compress U M) 0)
          (Δ_[dyStep j] ^[b] (fun t => P.pullGradient U t v) (i • dyStep j))) := by
    have r := pull_shift_rate P mu inv i b (pull_integer mu inv h hb)
    rcases le_or_gt i 14 with l|l
    · have y : AtOrder i (compress U M) := by
        by_cases z : i = 0
        · subst i; exact .zero _
        exact a.low _ (by omega) l
      exact StepRate.apply y r
    exact (a.collar i l (by omega)).mixed mu r (jets b (by omega) i) (a.mass i l hi)
  constructor
  · intro k le
    apply rate_product k (fun _ => compress U M) (fun _ t => P.pullGradient U t v)
    intro i b e
    subst k
    exact mixed _ _ (by omega) (by omega) (by omega)
  · apply steps_product 19 (fun _ => compress U M) (fun _ t => P.pullGradient U t v)
    intro i b e
    by_cases hb : b = 0
    · subst b
      rw [add_zero] at e
      subst i
      exact (a.collar 19 (by norm_num) le_rfl).endpoint mu
        (pull_shift_rate P mu inv 19 0 (AtOrder.zero _)) (jets 0 (by norm_num) 19) a.top
    by_cases hi : i = 0
    · subst i
      rw [zero_add] at e
      subst b
      simp only [zero_smul,Function.iterate_zero_apply]
      exact fixed_steps (x := fun j => Δ_[dyStep j] ^[19] (fun t => P.pullGradient U t v) 0)
        h (compress U M 0)
    have r := mixed i b (by omega) (by omega) e.le
    rw [e] at r
    exact r.square

set_option maxHeartbeats 460000 in
theorem matrix_half {A : ShapeCoefficient} {M : ℝ → ShapeCoefficient}
    (eq : ∀ t x, M t x = P.shiftMatrix A t x)
    (a : GraphMetric.CollarData 14 18 U S M)
    (h : HalfOrbit 18 (fun t => P.pullGradient U t v))
    (jets : ∀ b ≤ 4, CollarJet P U S v b) :
    HalfOrbit 18 (fun t => P.pullGradient U t (matrix U A v)) := by
  have e : (fun t => compress U M t (P.pullGradient U t v)) =
      fun t => P.metricOperator U t (P.pullGradient U t (matrix U A v)) := by
    funext t
    rw [← translated_matrix (P := P) mu inv eq,← P.translatedOperator_id mu inv]
    exact (P.translated_equation mu inv (A := matrix U A) (v := v) rfl t).trans
      (P.translated_equation mu inv (A := ContinuousLinearMap.id ℝ (gradientSpace U))
        (v := matrix U A v) (f := matrix U A v) rfl t).symm
  have z := product_orbit mu inv a h jets
  rw [e] at z
  have c (k : ℕ) : AtOrder k (P.metricOperator U) :=
    AtOrder.regular ((P.metricOperator_smooth U).of_le (by simp)).contDiffAt
  apply pull_half_recurrence P mu inv (matrix U A v) (P.metricOperator U)
    (K := 1) _ z.1 z.2
  · intro i b _ _ _ r
    exact StepRate.apply (c i) r
  · exact StepRate.square (StepRate.apply (n := 19) (m := 0) (c 19)
      (pull_shift_rate P mu inv 19 0 (AtOrder.zero _)))
  · intro x
    rw [one_mul,P.metricOperator_zero U]
    exact le_rfl

variable (cp : IsCompact K) (inq : ∀ t, Q.move t '' U = U)
include cp inq

omit mu inv cp inq in
theorem WindowWords.swap {n : ℕ} (a : WindowWords P Q K n v) :
    WindowWords Q P K n v := by
  induction n generalizing v with
  | zero => trivial
  | succ n ih =>
    obtain ⟨b,c,⟨w,d,g⟩,z,f,h⟩ := a
    exact ⟨ih b,c,⟨z,ih f,h⟩,w,ih d,g⟩

set_option maxHeartbeats 600000 in
omit cp inq in
theorem WindowWords.orbit {n b : ℕ} (a : WindowWords P Q K n v) (hb : b+2 ≤ n) :
    ContDiff ℝ b (fun t => P.pullGradient U t v) ∧
    VectorH (U ∩ K) 2 (iteratedDeriv b (fun t => P.pullGradient U t v) 0) := by
  induction b generalizing n v with
  | zero =>
    have x := a.vector
    rw [min_eq_left (by omega)] at x
    cases n with
    | zero => omega
    | succ n =>
      obtain ⟨w,_,d⟩ := a.2.2.1
      rw [Nat.cast_zero,contDiff_zero,iteratedDeriv_zero,P.pullGradient_zero mu inv]
      exact ⟨continuous_iff_continuousAt.mpr (fun t =>
        (P.generator_at mu inv d t).continuousAt),x⟩
  | succ b ih =>
    cases n with
    | zero => omega
    | succ n =>
      obtain ⟨w,k,d⟩ := a.2.2.1
      have e : deriv (fun t => P.pullGradient U t v) = fun t => P.pullGradient U t w :=
        funext fun t => (P.generator_at mu inv d t).deriv
      obtain ⟨r,s⟩ := ih k (by omega)
      constructor
      · rw [Nat.cast_succ,contDiff_succ_iff_deriv,e]
        exact ⟨fun t => (P.generator_at mu inv d t).differentiableAt,by simp,r⟩
      · rw [iteratedDeriv_succ',e]
        exact s

omit inq in
theorem WindowWords.jet (cs : IsCompact S) (sub : S ⊆ interior K)
    (side : ∀ x ∈ S, Cone.Side U x) (a : WindowWords P Q K 6 v) :
    ∀ b ≤ 4, CollarJet P U S v b := by
  intro b hb
  obtain ⟨r,s⟩ := a.orbit mu inv (b := b) (by omega)
  exact CollarJet.of_window P mu inv v cp cs sub side r.contDiffAt s

/-- The projected matrix product preserves the same Banach domain used for
the inverse equation. -/
theorem RegularOrbit.matrix_mul {A : ShapeCoefficient}
    (nz : ∀ x ∈ K, P.angularNormal Q x ≠ 0)
    (cs : IsCompact S) (sub : S ⊆ interior K) (side : ∀ x ∈ S, Cone.Side U x)
    (a : RegularOrbit P Q K v) (c : MatrixData 7 A)
    {M N : ℝ → ShapeCoefficient}
    (e : ∀ t x, M t x = P.shiftMatrix A t x)
    (d : ∀ t x, N t x = Q.shiftMatrix A t x)
    (m : GraphMetric.CollarData 14 18 U S M)
    (r : GraphMetric.CollarData 14 18 U S N) :
    RegularOrbit P Q K (matrix U A v) :=
  ⟨a.1.matrix_mul mu inv cp inq nz c,
    matrix_half mu inv e m a.2.1 (a.1.jet mu inv cp cs sub side),
    matrix_half mu inq d r a.2.2 (a.1.swap.jet mu inq cp cs sub side)⟩
