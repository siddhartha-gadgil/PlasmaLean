/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingOrbitMultiply
public import PlasmaLean.Design.CircularMovingOrbitStack

/-! # Localized projected source estimates with unshifted differences -/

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



open scoped ContDiff

variable {q n : ℕ} {U K : Set Space} {F : Space → ℝ → Space} {f : ℝ → gradientSpace U}

private theorem local_projected_bound (hK : IsCompact K) (c : ∀ t, Continuous (fun z => F z t))
    (off : ∀ x, x ∉ K → ∀ t, F x t = 0)
    (rep : ∀ t, ∀ u : potentials, ⟪f t,testMap U u⟫ =
      ∫ x in U, ⟪F x t,gradient u.val x⟫) (k : ℕ) (h : ℝ) :
    ‖Δ_[h] ^[k] f 0‖^2 ≤ ∫ x in K, ‖Δ_[h] ^[k] (F x) 0‖^2 := by
  have mem (t : ℝ) : MemLp (fun x => F x t) 2 (volume.restrict U) :=
    (c t).memLp_of_hasCompactSupport (HasCompactSupport.of_support_subset_isCompact hK
      (fun x hx => by by_contra e; exact hx (off x e t)))
  let v (t : ℝ) := (mem t).toLp _
  have e : f = fun t => (gradientSpace U).orthogonalProjectionOnto (v t) := by
    funext t
    apply test_ext
    intro u
    rw [rep,Submodule.inner_orthogonalProjectionOnto_eq_of_mem_right,L2.inner_def]
    apply integral_congr_ae
    filter_upwards [(mem t).coeFn_toLp,testVector_ae U u] with x hx hy
    rw [show v t x = F x t from hx,← hy]
    rfl
  have proj (m : ℕ) (t : ℝ) : Δ_[h] ^[m] f t =
      (gradientSpace U).orthogonalProjectionOnto (Δ_[h] ^[m] v t) := by
    induction m generalizing t with
    | zero => rw [e]; rfl
    | succ m ih => simp only [Function.iterate_succ_apply',fwdDiff,ih,map_sub]
  have ae (m : ℕ) (t : ℝ) :
      ∀ᵐ x ∂volume.restrict U, (Δ_[h] ^[m] v t) x = Δ_[h] ^[m] (F x) t := by
    induction m generalizing t with
    | zero => exact (mem t).coeFn_toLp
    | succ m ih =>
      simp only [Function.iterate_succ_apply',fwdDiff]
      filter_upwards [Lp.coeFn_sub (Δ_[h] ^[m] v (t+h)) (Δ_[h] ^[m] v t),
        ih (t+h),ih t] with x hx ha hb
      rw [hx,Pi.sub_apply,ha,hb]
  have outside (x) (hx : x ∉ K) : ‖Δ_[h] ^[k] (F x) 0‖^2 = 0 := by
    have z : F x = 0 := funext (off x hx)
    rw [z]
    have a (m : ℕ) : Δ_[h] ^[m] (0 : ℝ → Space) = 0 := by
      induction m with
      | zero => rfl
      | succ m ih => rw [Function.iterate_succ_apply',ih]; ext; simp [fwdDiff]
    simp [a]
  rw [proj]
  refine (pow_le_pow_left₀ (norm_nonneg _)
    ((gradientSpace U).norm_orthogonalProjectionOnto_apply_le _) 2).trans ?_
  rw [lp_two_mass,setIntegral_eq_integral_of_forall_compl_eq_zero outside]
  refine le_trans (b := ∫ x in U, ‖Δ_[h] ^[k] (F x) 0‖^2) ?_ ?_
  · exact le_of_eq (integral_congr_ae ((ae k 0).mono (fun x hx => congrArg (fun y : Space => ‖y‖^2) hx)))
  · apply setIntegral_le_integral _ (.of_forall fun _ => sq_nonneg _)
    apply Continuous.integrable_of_hasCompactSupport ((continuous_delta c _ _ _).norm.pow _)
    exact HasCompactSupport.of_support_subset_isCompact hK
      (fun x hx => by by_contra y; exact hx (outside x y))

/-- Transferring the profile to the gradient-space Riesz representative
does not cost derivatives. -/
theorem local_load_profile (hK : IsCompact K) (cont : ∀ t, Continuous (fun x => F x t))
    (cost : ∀ k ≤ n+1, DyCost n k K (fun j x => Δ_[dyStep j] ^[k] (F x) 0))
    (off : ∀ x, x ∉ K → ∀ t, F x t = 0)
    (rep : ∀ t, ∀ u : potentials, ⟪f t,testMap U u⟫ =
      ∫ x in U, ⟪F x t,gradient u.val x⟫) :
    (∀ k ≤ n, AtOrder k f) ∧ HalfOrbit n f := by
  have b := local_projected_bound hK cont off rep
  have d (k) (hk : k ≤ n+1) :
      DyCost n k K (fun j x => Δ_[dyStep j] ^[k] (F x) 0) := by
    exact cost k hk
  constructor
  · intro k hk
    obtain ⟨C,p,h⟩ := (d k (by omega)).low hk
    refine ⟨√C,by positivity,fun j => ?_⟩
    have u := dyStep_pos j
    apply le_of_sq_le_sq _ (by positivity)
    rw [mul_pow,sq_sqrt p]
    exact (b _ _).trans (h j)
  · apply ((d (n+1) le_rfl).top rfl).of_nonneg_of_le (fun _ => by positivity)
    exact fun j => mul_le_mul_of_nonneg_left (b _ _) (by positivity)


open scoped ShapeCoefficient

open Metric

private theorem projected_cut {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {K Ω : Set Space} (cp : IsCompact K) (op : IsOpen Ω) (sub : K ⊆ Ω)
    {f : Space → E} {n : ℕ} (sm : ContDiffOn ℝ n f Ω) :
    ∃ g : Space → E, ContDiff ℝ n g ∧ HasCompactSupport g ∧ ∀ x ∈ K, g =ᶠ[𝓝 x] f := by
  obtain ⟨δ,pδ,hδ⟩ := cp.exists_cthickening_subset_open op sub
  obtain ⟨χ,smooth,_,supp,one⟩ := exists_contDiff_support_eq_eq_one_iff (n := n)
    isOpen_thickening isClosed_cthickening
    (cthickening_subset_thickening' pδ (half_lt_self pδ) K)
  have subχ : tsupport χ ⊆ cthickening δ K := by
    unfold tsupport
    rw [supp]
    exact closure_minimal (thickening_subset_cthickening _ _) isClosed_cthickening
  have comp : HasCompactSupport χ := cp.cthickening.of_isClosed_subset (isClosed_tsupport χ) subχ
  refine ⟨χ • f,contDiff_iff_contDiffAt.mpr ?_,comp.smul_right,?_⟩
  · intro x
    by_cases hx : x ∈ Ω
    · exact (show ContDiff ℝ n χ by simpa using smooth).contDiffAt.smul
        (sm.contDiffAt (op.mem_nhds hx))
    · apply (contDiffAt_const (c := (0:E))).congr_of_eventuallyEq
      filter_upwards [notMem_tsupport_iff_eventuallyEq.mp
        (show x ∉ tsupport χ from fun h => hx (hδ (subχ h)))] with y hy
      simp [show χ y = 0 from hy]
  · intro x hx
    have m : x ∈ thickening (δ/2) K := self_subset_thickening (half_pos pδ) K hx
    filter_upwards [isOpen_thickening.mem_nhds m] with y hy
    simp [(one y).mp (thickening_subset_cthickening _ _ hy)]




variable {P Q : AmbientShift} {L S : Set Space} {B Y : Space → Space}
  {A : ShapeCoefficient} {v : gradientSpace U}

theorem projected_source (mu : MeasurableSet U) (cp : IsCompact L)
    (m : MemLp B 2 (volume.restrict (U ∩ L))) (off : ∀ x, x ∉ L → A x = 0)
    (reg : Reference19 (closure U) L B) :
    ∃ Y : Space → Space, ContDiff ℝ 19 Y ∧
      ∀ u : potentials, ⟪graphLoad cp m A,testMap U u⟫ =
        ∫ x in U, ⟪A x (Y x),gradient u.val x⟫ := by
  obtain ⟨Ω,op,sub,c⟩ := reg
  obtain ⟨Y,cy,_,eq⟩ := projected_cut (n := 19) (cp.inter_left isClosed_closure) op sub c
  refine ⟨Y,cy,fun u => ?_⟩
  rw [graphLoad_pair cp m A off]
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem mu,testVector_ae U u] with x hx hu
  change ⟪A x (B x),(testVector U u).val x⟫ = _
  rw [hu]
  by_cases p : x ∈ L
  · rw [(eq x ⟨subset_closure hx,p⟩).self_of_nhds]
  simp [off x p]

theorem projected_words (mu : MeasurableSet U) (inv : ∀ t, P.move t '' U = U)
    (cp : IsCompact K) (inq : ∀ t, Q.move t '' U = U)
    (nz : ∀ x ∈ K, P.angularNormal Q x ≠ 0) (hL : IsCompact L)
    (off : ∀ x, x ∉ L → A x = 0) (ca : ContDiff ℝ 14 (⇑A))
    (cy : ContDiff ℝ 19 Y)
    (rep : ∀ u : potentials, ⟪v,testMap U u⟫ =
      ∫ x in U, ⟪A x (Y x),gradient u.val x⟫) :
    WindowWords P Q K 6 v := by
  apply WindowWords.of_cascade mu inv cp inq nz
  refine Cascade.source v _ ((ca.clm_apply (cy.of_le (by norm_num))).of_le (by norm_num)) ?_ rep
  apply HasCompactSupport.of_support_subset_isCompact hL
  intro x hx
  by_contra n
  exact hx (by simp [off x n])

theorem half_of_translated (mu : MeasurableSet U) (inv : ∀ t, P.move t '' U = U)
    (a : ∀ k ≤ 18, AtOrder k (P.translatedLoad v))
    (b : HalfOrbit 18 (P.translatedLoad v)) :
    HalfOrbit 18 (fun t => P.pullGradient U t v) := by
  have e : P.translatedLoad v =
      fun t => P.metricOperator U t (P.pullGradient U t v) := by
    funext t
    rw [← P.translatedOperator_id mu inv]
    exact (P.translated_equation mu inv (A := ContinuousLinearMap.id ℝ (gradientSpace U))
      (v := v) (f := v) rfl t).symm
  rw [e] at a b
  have c (k : ℕ) : AtOrder k (P.metricOperator U) :=
    AtOrder.regular ((P.metricOperator_smooth U).of_le (by simp)).contDiffAt
  apply pull_half_recurrence P mu inv v (P.metricOperator U)
    (K := 1) _ a b
  · intro i b _ _ _ r
    exact StepRate.apply (c i) r
  · exact StepRate.square (StepRate.apply (n := 19) (m := 0) (c 19)
      (pull_shift_rate P mu inv 19 0 (AtOrder.zero _)))
  · intro x
    rw [one_mul,P.metricOperator_zero U]
    exact le_rfl


end Persist.GraphMetric
end PlasmaLean.Circular.Construction.Flow
