/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingOrbitGraph
public import PlasmaLean.Design.CircularMovingConeOrbit

/-! # Coefficient hypotheses of the collar recurrence -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow
open Set Filter Topology Fields MeasureTheory Real
open scoped Interval
open PolynomialField Vacuum Design.RationalStellarator Real Rotation
open Harmonic Axis Control Forms Contract CircleEquation
open PlasmaLean.Circular.CoilControl.Newton

namespace Persist.GraphMetric

open PhaseData Frequency CoilControl CoilControl.SmoothBoundary
open CurvedFace
open scoped RealInnerProductSpace
open Fields.QSRank AmbientShift
open CoilControl.Newtonian Newtonian.Smooth





open scoped fwdDiff


variable {U O S : Set Space} {M : ℝ → ShapeCoefficient} {a b n : ℕ}




open scoped ContDiff

variable {q : ℕ} {K : Set Space}

/-- Exactly the coefficient inputs for the two-regime collar estimate. -/
structure CollarData (q n : ℕ) (U S : Set Space) (M : ℝ → ShapeCoefficient) : Prop where
  low : ∀ a : ℕ, 0 < a → a ≤ q → AtOrder a (compress U M)
  collar : ∀ a : ℕ, q < a → a ≤ n+1 → CollarMatrix U S M a
  mass : ∀ a : ℕ, q < a → a ≤ n → ∃ B : ℝ, 0 ≤ B ∧ ∀ᶠ j in atTop,
      matrixMass U (Δ_[dyStep j] ^[a] M 0) ≤ B * (dyStep j^a)^2
  top : Summable (fun j => ((2:ℝ)^j)^(2*n+1) * matrixMass U (Δ_[dyStep j] ^[n+1] M 0))

private theorem matrix_delta (M : ℝ → ShapeCoefficient) (x : Space) (t h : ℝ) (k : ℕ) :
    (Δ_[h] ^[k] M t) x = Δ_[h] ^[k] (fun z => M z x) t := by
  induction k generalizing t with
  | zero => rfl
  | succ k ih => simp only [Function.iterate_succ_apply',fwdDiff,sub_apply,ih]

private theorem outside_delta (off : ∀ t x, x ∉ K → M t x = M 0 x)
    {x : Space} (hx : x ∉ K) (t h : ℝ) (k : ℕ) (p : 0 < k) :
    (Δ_[h] ^[k] M t) x = 0 := by
  rw [matrix_delta]
  have e : (fun z => M z x) = fun _ => M 0 x := funext fun t => off _ _ hx
  rw [e]
  cases k with
  | zero => omega
  | succ k =>
    clear p
    induction k generalizing t with
    | zero => simp [fwdDiff]
    | succ k ih =>
      rw [Function.iterate_succ_apply']
      simp only [fwdDiff,ih,sub_zero]

theorem CollarData.of_profile (hK : IsCompact K)
    (smooth : ContDiff ℝ q M) (off : ∀ t x, x ∉ K → M t x = M 0 x)
    (away : ∀ x ∈ closure U \ S, ContDiffAt ℝ (↑(n+1 : ℕ))
      (fun p : Space × ℝ => M p.2 p.1) (x,0))
    (c : DyProfile q n K (fun x t => M t x)) :
    CollarData q n U S M := by
  have data (k : ℕ) (hk : k ≤ n+1) :
      DyCost n k K (fun j x => (Δ_[dyStep j] ^[k] M 0) x) := by
    simpa only [matrix_delta,zero_smul] using c.cost _ hk 0
  have fin (k j : ℕ) (pk : 0 < k) :
      Integrable (fun x => ‖(Δ_[dyStep j] ^[k] M 0) x‖^2) volume := by
    apply Continuous.integrable_of_hasCompactSupport
    · exact (Δ_[dyStep j] ^[k] M 0).continuous.norm.pow _
    · apply HasCompactSupport.of_support_subset_isCompact hK
      intro x hx
      by_contra h
      exact hx (by simp [outside_delta off h _ _ k pk])
  have b (k j : ℕ) (pk : 0 < k) : matrixMass U (Δ_[dyStep j] ^[k] M 0) ≤
      ∫ x in K, ‖(Δ_[dyStep j] ^[k] M 0) x‖^2 := by
    rw [setIntegral_eq_integral_of_forall_compl_eq_zero (fun x hx => by
      simp [outside_delta off hx _ _ k pk])]
    exact setIntegral_le_integral (fin k j pk) (.of_forall fun _ => sq_nonneg _)
  refine ⟨fun a _ ha => ?_,fun a ha le => ?_,fun a ha le => ?_,?_⟩
  · apply AtOrder.regular
    have s : ContDiffAt ℝ a M 0 := (smooth.of_le (by exact_mod_cast ha)).contDiffAt
    exact contDiffAt_const.clm_comp (((multiplier U).contDiff.contDiffAt.comp 0 s).clm_comp
      contDiffAt_const)
  · refine ⟨.of_forall (fun j => (fin a j (by omega)).integrableOn),fun O op sub => ?_⟩
    have cp : IsCompact ((K ∩ closure U) \ O) := (hK.inter_right isClosed_closure).diff op
    obtain ⟨C,p,e⟩ := uniform_delta (n := a) cp c.cont (fun x hx =>
      (away x ⟨hx.1.2,fun m => hx.2 (sub m)⟩).of_le (by exact_mod_cast le)) 0
    refine ⟨C,p,.of_forall (fun j x hx => ?_)⟩
    by_cases h : x ∈ K
    · rw [matrix_delta]
      simpa only [zero_smul] using e j x ⟨⟨h,subset_closure hx.1⟩,hx.2⟩
    rw [outside_delta off h _ _ _ (by omega),norm_zero]
    have pp := dyStep_pos j
    positivity
  · obtain ⟨B,p,h⟩ := (data a (by omega)).low le
    exact ⟨B,p,.of_forall (fun j => (b a j (by omega)).trans (h j))⟩
  · apply ((data (n+1) le_rfl).top rfl).of_nonneg_of_le
      (fun _ => mul_nonneg (by positivity) (integral_nonneg fun _ => sq_nonneg _))
    intro j
    exact mul_le_mul_of_nonneg_left (b _ j (by omega)) (by positivity)

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (P : AmbientShift) (D : X →ₗ[ℝ] (Space → Space)) {u : X}

private theorem det_contDiff : ContDiff ℝ ∞ (fun A : Space →L[ℝ] Space => A.det) := by
  have e (A : Space →L[ℝ] Space) : A.det =
      (LinearMap.toMatrix (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis
        (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis A.toLinearMap).det :=
    (LinearMap.det_toMatrix _ _).symm
  have c (i j : Fin 3) : ContDiff ℝ ∞
      (fun A : Space →L[ℝ] Space => A (EuclideanSpace.single j 1) i) :=
    (EuclideanSpace.proj i : Space →L[ℝ] ℝ).contDiff.comp
      (contDiff_id.clm_apply contDiff_const)
  simp_rw [e,Matrix.det_fin_three]
  simp [LinearMap.toMatrix_apply]
  fun_prop

theorem metric_local {x : Space} (c : ContDiffAt ℝ ∞ (D u) x)
    (i : (jac D u x).IsInvertible) (d : 0 < (jac D u x).det) :
    ContDiffAt ℝ ∞ (metric D u) x := by
  have cj : ContDiffAt ℝ ∞ (jac D u) x :=
    (contDiffAt_id.add c).fderiv_right (by simp)
  have ci := (i.contDiffAt_map_inverse (n := ∞)).comp x cj
  have cd := (det_contDiff.contDiffAt.comp x cj).abs d.ne'
  let adj : (Space →L[ℝ] Space) →L[ℝ] (Space →L[ℝ] Space) :=
    ContinuousLinearMap.adjoint.toContinuousLinearEquiv.toContinuousLinearMap
  exact cd.smul (ci.clm_comp (adj.contDiff.contDiffAt.comp _ ci))

/-- All four coefficient estimates needed by the collar recurrence follow
from the endpoint energy of the original displacement. -/
theorem CollarData.of_graph (hK : IsCompact K) (p : n ≤ 2*q)
    (cu : ContDiff ℝ (q+1) (D u)) (ku : HasCompactSupport (D u)) (energy :
      Summable (fun j : ℕ => ((2:ℝ)^j)^(2*n+1) * motionEnergy (shiftedMotion P (D u) (n+1) j)))
    (inv : ∀ x, (jac D u x).IsInvertible) (pos : ∀ x, 0 < (jac D u x).det)
    (away : ∀ x ∈ closure U \ S, ContDiffAt ℝ ∞ (D u) x)
    (smooth : ContDiff ℝ q M) (off : ∀ t x, x ∉ K → M t x = M 0 x)
    (eq : ∀ t x, M t x = P.shiftMatrix (metric D u) t x) : CollarData q n U S M := by
  apply CollarData.of_profile hK smooth off
  · intro x hx
    simp_rw [eq]
    have cm : ContDiffAt ℝ ∞ (fun z : Space × ℝ => P.move z.2 z.1) (x,0) :=
      (P.smooth.comp (contDiff_snd.prodMk contDiff_fst)).contDiffAt
    have ca : ContDiffAt ℝ ∞ (metric D u) (P.move 0 x) := by
      rw [P.zero]
      exact metric_local D (away x hx) (inv _) (pos _)
    have cb : ContDiff ℝ ∞ (fun z : Space × ℝ => P.backward z.2 z.1) :=
      P.backward_smooth.comp (contDiff_snd.prodMk contDiff_fst)
    have cp : ContDiff ℝ ∞ (fun z : Space × ℝ => P.piolaMatrix z.2 z.1) :=
      P.piolaMatrix_smooth.comp (contDiff_snd.prodMk contDiff_fst)
    let adj : (Space →L[ℝ] Space) →L[ℝ] (Space →L[ℝ] Space) :=
      ContinuousLinearMap.adjoint.toContinuousLinearEquiv.toContinuousLinearMap
    exact (cp.contDiffAt.clm_comp ((ca.comp (f := fun z : Space × ℝ => P.move z.2 z.1)
      (x,0) cm).clm_comp (adj.contDiff.comp cb).contDiffAt)).of_le (by simp)
  · simp_rw [eq]
    exact P.graphMetric_profile D hK p cu ku energy inv pos
