/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphShiftCompletion
public import PlasmaLean.Design.CircularMovingGraphKineticMap

/-! # Normal Fourier traces on the shifted energy completion -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow

open Set Fields Real
open PolynomialField Vacuum Design.RationalStellarator Rotation
open Harmonic Axis Control Forms Contract CircleEquation
open PlasmaLean.Circular.CoilControl.Newton

namespace Persist.GraphMetric

open MeasureTheory PhaseData Frequency CoilControl CoilControl.SmoothBoundary Metric Stress

variable {K : Set Space} {n : ℕ} {j : Jet K n} {A B D E : Map3} {l : ℝ}


private theorem mass_single {a : FaceMode → ℂ} (k : FaceMode) :
    ‖a k‖^2 ≤ modeMass {k} a := by
  rw [modeMass,Finset.sum_singleton]
  exact le_mul_of_one_le_left (sq_nonneg _) (one_le k 0)

private theorem trace_extend {X V : Type} [AddCommGroup X] [Module ℝ X]
    [NormedAddCommGroup V] [NormedSpace ℝ V] (i : X →ₗ[ℝ] V) (d : DenseRange i)
    (f : FaceMode → X →ₗ[ℝ] ℂ) {C : ℝ} (pc : 0 < C)
    (bd : ∀ u k, ‖f k u‖^2 ≤ C * ‖i u‖^2) :
    ∃ a : FaceMode → V →L[ℝ] ℂ, ∀ u k, a k (i u) = f k u := by
  refine ⟨fun k => (f k).extendOfNorm i,?_⟩
  intro u k
  refine LinearMap.extendOfNorm_eq d ⟨Real.sqrt C,?_⟩ u
  intro x
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow,Real.sq_sqrt pc.le]
  exact bd x k

private theorem mass_continuous {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (a : FaceMode → V →L[ℝ] ℂ) (S : Finset FaceMode) :
    Continuous (fun x => modeMass S (fun k => a k x)) := by
  unfold modeMass
  fun_prop

/-- Both families of Fourier coefficients extend uniquely from the dense
motion space. A common bound still holds for all pairs of finite truncations. -/
theorem completion_trace (v : TraceVacuum l j A B D E) (H : Space → Space) (N M : Map3)
    (hc : ContinuousOn H K) {Y : Type} [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]
    {J : motions v H N M hc →ₗ[ℝ] Y} {Q : QuadraticForm ℝ (motions v H N M hc)}
    {c C : ℝ} (s : ShiftCompletion J Q c) (pc : 0 < C)
    (bd : ∀ u : motions v H N M hc, ∀ S T : Finset FaceMode,
      modeMass S (loadCoeff u.val.1) + modeMass T (loadCoeff u.val.2.1) ≤ C * ‖s.i u‖^2) :
    ∃ a b : FaceMode → s.V →L[ℝ] ℂ,
      (∀ u k, a k (s.i u) = loadCoeff u.val.1 k) ∧
      (∀ u k, b k (s.i u) = loadCoeff u.val.2.1 k) ∧
      ∀ x : s.V, ∀ S T : Finset FaceMode,
        modeMass S (fun k => a k x) + modeMass T (fun k => b k x) ≤ C * ‖x‖^2 := by
  let eval (k : FaceMode) : (↥({k} : Finset FaceMode) → ℂ) →ₗ[ℝ] ℂ :=
    LinearMap.proj ⟨k,Finset.mem_singleton_self k⟩
  let f (k : FaceMode) := (eval k).comp
    ((LinearMap.fst ℝ _ _).comp (lowTrace v H N M hc {k}))
  let g (k : FaceMode) := (eval k).comp
    ((LinearMap.snd ℝ _ _).comp (lowTrace v H N M hc {k}))
  have bf (u : motions v H N M hc) (k) : ‖f k u‖^2 ≤ C * ‖s.i u‖^2 := by
    apply (mass_single (a := loadCoeff u.val.1) k).trans
    simpa only [modeMass,Finset.sum_empty,add_zero] using bd u {k} ∅
  have bg (u : motions v H N M hc) (k) : ‖g k u‖^2 ≤ C * ‖s.i u‖^2 := by
    apply (mass_single (a := loadCoeff u.val.2.1) k).trans
    simpa only [modeMass,Finset.sum_empty,zero_add] using bd u ∅ {k}
  obtain ⟨a,ea⟩ := trace_extend s.i s.dense f pc bf
  obtain ⟨b,eb⟩ := trace_extend s.i s.dense g pc bg
  refine ⟨a,b,ea,eb,?_⟩
  intro x S T
  refine s.dense.induction ?_ (isClosed_le
    ((mass_continuous a S).add (mass_continuous b T)) (continuous_const.mul (continuous_norm.pow 2))) x
  rintro _ ⟨u,rfl⟩
  simp_rw [ea,eb]
  exact bd u S T

end Persist.GraphMetric
end PlasmaLean.Circular.Construction.Flow
