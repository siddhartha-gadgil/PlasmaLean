/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphVelocityAverageCompact
public import PlasmaLean.Design.CircularMovingGraphAngularStep

/-! # Uniform bounds on the six jump tests -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel

open MeasureTheory Set PlasmaLean.Contract
open scoped NNReal

open Fields Real
open scoped RealInnerProductSpace

namespace Average
open Metric
open scoped ENNReal

open scoped ContDiff Topology

open Filter Topology

open FourierTransform
open scoped SchwartzMap

variable {P C : ℝ} {ψ : Space → ℝ}

private theorem quadratic (c : ContDiff ℝ ∞ ψ) (pc : 0 ≤ C)
    (b : ∀ p ∈ closedBall (0 : Space) P, ∀ i : ℕ, i ≤ 2 → ‖iteratedFDeriv ℝ i ψ p‖ ≤ C)
    {p q : Space} (hp : p ∈ closedBall 0 P) (hq : q ∈ closedBall 0 P) :
    ‖ψ q - ψ p - fderiv ℝ ψ p (q-p)‖ ≤ C * ‖q-p‖^2 := by
  let L := fderiv ℝ ψ p
  let g := fun x => ψ x - L x
  have d : ∀ x, HasFDerivAt g (fderiv ℝ ψ x - L) x :=
    fun x => ((c.differentiable (by simp) x).hasFDerivAt.sub L.hasFDerivAt)
  have u : ∀ x ∈ closedBall (0 : Space) P ∩ closedBall p ‖q-p‖, ‖fderiv ℝ g x‖ ≤ C * ‖q-p‖ := by
    intro x hx
    rw [(d x).fderiv]
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (show ‖x-p‖ ≤ ‖q-p‖ by
      simpa [dist_eq_norm] using hx.2) pc)
    apply (convex_closedBall (0 : Space) P).norm_image_sub_le_of_norm_fderiv_le
      (𝕜 := ℝ) (f := fderiv ℝ ψ) _ _ hp hx.1
    · have dc : ContDiff ℝ 1 (fderiv ℝ ψ) := c.fderiv_right (by simp)
      exact fun y _ => dc.differentiable (by simp) y
    · intro y hy
      rw [← norm_iteratedFDeriv_one,norm_iteratedFDeriv_fderiv]
      exact b _ hy _ le_rfl
  have h := ((convex_closedBall (0 : Space) P).inter (convex_closedBall p ‖q-p‖)).norm_image_sub_le_of_norm_fderiv_le
    (fun x _ => (d x).differentiableAt) u ⟨hp,mem_closedBall_self (norm_nonneg _)⟩
      ⟨hq,by simp [dist_eq_norm]⟩
  rw [map_sub,show ψ q - ψ p - (fderiv ℝ ψ p q - fderiv ℝ ψ p p) = g q - g p by
    unfold g L; ring,sq,← mul_assoc]
  exact h


/-- Six physical angular jumps, with the angular frequency evaluated before each turn. -/
def jumps (ρ : ℝ → ℝ) (h : ℝ) (ψ : Space → ℝ) (p : Space) :=
  ((∑ k : Turn, ψ (turn (angularStep (ρ ‖p‖) h) k p))/6 - ψ p)/h

private theorem sum_bound (c : ContDiff ℝ ∞ ψ) (pc : 0 ≤ C)
    (b : ∀ p ∈ closedBall (0 : Space) P, ∀ i : ℕ, i ≤ 2 → ‖iteratedFDeriv ℝ i ψ p‖ ≤ C)
    {p : Space} (hp : p ∈ closedBall 0 P) (θ : ℝ) :
    ‖(∑ k : Turn, ψ (turn θ k p)) - 6 * ψ p‖ ≤
      6 * (1-angularFactor θ)*C*(2*‖p‖^2 + ‖p‖) := by
  let L := fderiv ℝ ψ p
  have d : 0 ≤ 1-angularFactor θ := by unfold angularFactor; linarith [cos_le_one θ]
  have dv : ∑ k : Turn, ‖turn θ k p - p‖^2 = 12 * (1-angularFactor θ)*‖p‖^2 := by
    simp_rw [norm_sub_sq_real,turn_norm_sq]
    rw [Finset.sum_add_distrib,Finset.sum_sub_distrib,← Finset.mul_sum,
      ← sum_inner,turn_sum,real_inner_smul_left,real_inner_self_eq_norm_sq]
    simp [Turn]
    ring
  have r := (norm_sum_le Finset.univ (fun k : Turn =>
    ψ (turn θ k p) - ψ p - L (turn θ k p - p))).trans (Finset.sum_le_sum fun k _ =>
      quadratic c pc b hp (q := turn θ k p) (by
        simp only [mem_closedBall,dist_zero_right] at hp ⊢
        exact (turnLinear θ k).norm_map p |>.le.trans hp))
  rw [Finset.sum_sub_distrib,Finset.sum_sub_distrib,← map_sum,Finset.sum_sub_distrib,
    turn_sum,← Finset.mul_sum,dv,Finset.sum_const,Finset.sum_const] at r
  have six : Finset.univ.card (α := Turn) = 6 := by simp [Turn]
  rw [six,nsmul_eq_mul,← Nat.cast_smul_eq_nsmul ℝ] at r
  norm_num at r
  have l : ‖L‖ ≤ C := by simpa [norm_iteratedFDeriv_one] using b p hp 1 (by norm_num)
  have v : ‖6 * angularFactor θ * L p - 6 * L p‖ ≤ 6 * (1-angularFactor θ)*(C*‖p‖) := by
    rw [show 6 * angularFactor θ * L p - 6 * L p = -(6 * (1-angularFactor θ)*(L p)) by ring,
      norm_neg,norm_mul,Real.norm_eq_abs,abs_of_nonneg (by positivity)]
    exact mul_le_mul_of_nonneg_left (L.le_of_opNorm_le l p) (by positivity)
  rw [← Real.norm_eq_abs] at r
  exact (norm_le_norm_sub_add _ _).trans ((add_le_add r v).trans_eq (by ring))

/-- Pointwise order-two estimate; the factor r+2r² retains the small-momentum gain. -/
theorem jumps_bound (c : ContDiff ℝ ∞ ψ) (pc : 0 ≤ C)
    (b : ∀ p ∈ closedBall (0 : Space) P, ∀ i : ℕ, i ≤ 2 → ‖iteratedFDeriv ℝ i ψ p‖ ≤ C)
    {p : Space} (hp : p ∈ closedBall 0 P) {ρ : ℝ → ℝ} (pr : 0 ≤ ρ ‖p‖)
    {h : ℝ} (ph : 0 < h) :
    ‖jumps ρ h ψ p‖ ≤ 2*ρ ‖p‖*C*(2*‖p‖^2 + ‖p‖) := by
  let θ := angularStep (ρ ‖p‖) h
  have ht : θ^2 ≤ 6*ρ ‖p‖*h := by
    unfold θ angularStep
    exact (pow_le_pow_left₀ (by positivity) (min_le_right _ _) 2).trans_eq
      (sq_sqrt (by positivity))
  have hf : 1-angularFactor θ ≤ 2*ρ ‖p‖*h := by
    have u := pow_le_pow_left₀ (abs_nonneg _) (abs_sin_le_abs (x := θ/2)) 2
    rw [sq_abs,sq_abs] at u
    unfold angularFactor
    have r := cos_two_mul_eq_one_sub (θ/2)
    rw [show 2*(θ/2) = θ by ring] at r
    linarith
  rw [jumps,norm_div,Real.norm_eq_abs h,abs_of_pos ph,div_le_iff₀ ph,div_sub'
    (by norm_num : (6:ℝ) ≠ 0),norm_div,Real.norm_eq_abs (6:ℝ),abs_of_pos (by norm_num : (0:ℝ)<6),
    div_le_iff₀ (by norm_num : (0:ℝ)<6)]
  unfold θ at hf
  refine (sum_bound c pc b hp _).trans ?_
  exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hf (by norm_num : (0:ℝ)≤6)) pc)
    (by positivity : 0 ≤ 2*‖p‖^2 + ‖p‖)).trans_eq (by ring)
private theorem turn_cont (k : Turn) :
    Continuous (fun x : ℝ × Space => turn x.1 k x.2) := by
  apply (PiLp.continuous_toLp 2 (fun _ : Fin 3 => ℝ)).comp
    (f := fun x : ℝ × Space => (turn x.1 k x.2).ofLp)
  apply continuous_pi
  intro j
  rcases k with ⟨i,b⟩
  fin_cases i <;> cases b <;> fin_cases j <;> simp [turn] <;> fun_prop

/-- An annulus suffices, even for a singular collision frequency. -/
theorem jumps_annulus {ρ : ℝ → ℝ} (ct : ContinuousOn ρ (Ioi 0))
    (pr : ∀ r > 0, 0 ≤ ρ r) {a : ℝ} (pa : 0 < a) (P : ℝ) :
    ∃ H : ℝ, 0 ≤ H ∧ ∀ h : ℝ, 0 < h → ∀ ψ : Space → ℝ,
      ContDiff ℝ ∞ ψ → (∀ p, ‖p‖ < a → ψ p = 0) →
      Continuous (jumps ρ h ψ) ∧ ∀ C : ℝ, 0 ≤ C →
        (∀ p ∈ closedBall (0 : Space) P, ∀ i : ℕ, i ≤ 2 → ‖iteratedFDeriv ℝ i ψ p‖ ≤ C) →
        ∀ p ∈ closedBall (0 : Space) P, ‖jumps ρ h ψ p‖ ≤ H*C := by
  let r := fun x => ρ (max a x)
  have cr : Continuous r := ct.comp_continuous (continuous_const.max continuous_id)
    (fun x => pa.trans_le (le_max_left _ _))
  let B := fun p : Space => 2*r ‖p‖*(2*‖p‖^2 + ‖p‖)
  have cb : Continuous B := by unfold B; fun_prop
  obtain ⟨D,bd⟩ := (isCompact_closedBall (0 : Space) P).exists_bound_of_continuousOn cb.continuousOn
  refine ⟨|D|,abs_nonneg _,fun h ph ψ c z => ?_⟩
  have eq : jumps ρ h ψ = jumps r h ψ := by
    funext p
    rcases le_or_gt a ‖p‖ with hp|hp
    · simp [jumps,r,max_eq_right hp]
    · have u : ∀ b k, ψ (turn b k p) = 0 :=
        fun b k => z _ (lt_of_eq_of_lt ((turnLinear b k).norm_map p) hp)
      simp [jumps,u]
  rw [eq]
  constructor
  · unfold jumps
    refine Continuous.div_const (Continuous.sub (Continuous.div_const
      (continuous_finsetSum _ fun k _ => c.continuous.comp ((turn_cont k).comp
        (show Continuous (fun p : Space => (angularStep (r ‖p‖) h,p)) by
          unfold angularStep; fun_prop))) _) c.continuous) _
  intro C pc b p hp
  refine (jumps_bound c pc b hp (ρ := r) (pr _ (pa.trans_le (le_max_left _ ‖p‖))) ph).trans ?_
  have u : B p ≤ |D| := (le_abs_self _).trans ((bd p hp).trans (le_abs_self _))
  exact le_trans (by unfold B; ring_nf; exact le_rfl) (mul_le_mul_of_nonneg_right u pc)
