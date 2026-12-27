/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelCollision

/-! # Relativistic velocity averaging -/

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

/-- A uniform bound on every parallel chord controls volume by translation averaging. -/
theorem slice {P d : ℝ} {S : Set Space} (ms : MeasurableSet S)
    (sub : S ⊆ closedBall 0 P) (e : Space) (he : ‖e‖ = 1)
    (width : ∀ p : Space, ∀ s t : ℝ, p + s • e ∈ S → p + t • e ∈ S → |s-t| ≤ d) :
    volume S ≤ ENNReal.ofReal (2*d) * volume (closedBall (0 : Space) (P+1)) := by
  let A := {z : Space × ℝ | z.2 ∈ Icc (0:ℝ) 1 ∧ z.1 + z.2 • e ∈ S}
  have ma : MeasurableSet A := (measurableSet_Icc.preimage measurable_snd).inter
    (ms.preimage (measurable_fst.add (measurable_snd.smul measurable_const)))
  have eq : (volume.prod volume) A = volume S := by
    rw [Measure.prod_apply_symm ma]
    have h : ∀ t : ℝ, volume ((fun x => (x,t)) ⁻¹' A) =
        (Icc (0:ℝ) 1).indicator (fun _ => volume S) t := by
      intro t
      by_cases h : t ∈ Icc (0:ℝ) 1
      · rw [indicator_of_mem h]
        convert measure_preimage_add_right volume (t • e) S using 2
        ext p
        simp only [A,mem_preimage,mem_ofPred_eq,h,true_and]
      · rw [indicator_of_notMem h,show (fun x : Space => (x,t)) ⁻¹' A = ∅ from
            eq_empty_of_forall_notMem (fun _ hx => h hx.1),measure_empty]
    simp_rw [h]
    simp [lintegral_indicator_const measurableSet_Icc, Real.volume_Icc]
  rw [← eq, Measure.prod_apply ma, ← lintegral_indicator_const measurableSet_closedBall]
  refine lintegral_mono fun p => ?_
  by_cases ne : (Prod.mk p ⁻¹' A).Nonempty
  · obtain ⟨s,hs⟩ := ne
    have b : p ∈ closedBall (0 : Space) (P+1) := by
      have h := sub hs.2
      rw [mem_closedBall,dist_zero_right] at h ⊢
      calc
        ‖p‖ = ‖(p+s • e) - s • e‖ := by simp
        _ ≤ _ := (norm_sub_le ..).trans (add_le_add h (by
          rw [norm_smul,he,mul_one,Real.norm_eq_abs,abs_of_nonneg hs.1.1]
          exact hs.1.2))
    rw [indicator_of_mem b]
    have sub' : Prod.mk p ⁻¹' A ⊆ Icc (s-d) (s+d) := by
      intro t ht
      have h := abs_le.mp (width p s t hs.2 ht.2)
      exact ⟨by linarith,by linarith⟩
    refine (measure_mono sub').trans ?_
    rw [Real.volume_Icc,show s+d-(s-d) = 2*d by ring]
  · simp [Set.not_nonempty_iff_eq_empty.mp ne]

open Collision

/-- Streaming velocity in units with c = 1. -/
def V (m : ℝ) (p : Space) := (H m p)⁻¹ • p

variable {m P : ℝ}

private theorem Hpos (hm : 0 < m) (p : Space) : 0 < H m p := by
  unfold H
  positivity

/-- Continuous even at the origin for positive rest mass. -/
theorem continuous_V (hm : 0 < m) : Continuous (V m) :=
  (show Continuous (H m) by unfold H; fun_prop).inv₀ (fun p => (Hpos hm p).ne')
    |>.smul continuous_id

/-- The velocity is subluminal. -/
theorem V_bound (hm : 0 < m) (p : Space) : ‖V m p‖ ≤ 1 := by
  rw [V,norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr (Hpos hm p)),
    inv_mul_le_iff₀ (Hpos hm p),mul_one]
  unfold H
  exact Real.le_sqrt_of_sq_le (by nlinarith)

private def slopeV (m : ℝ) (p e : Space) :=
  (H m p ^ 2 - ⟪p,e⟫^2)/(H m p ^ 3)

private theorem dV (hm : 0 < m) (p e : Space) (he : ‖e‖ = 1) (t : ℝ) :
    HasDerivAt (fun s : ℝ => ⟪V m (p+s • e),e⟫) (slopeV m (p+t • e) e) t := by
  have d : HasDerivAt (fun s : ℝ => p+s • e) e t := by
    simpa using ((hasDerivAt_id' t).smul_const e).const_add p
  have dn := (d.norm_sq.const_add (m^2)).sqrt (by positivity)
  have hp := Hpos hm (p+t • e)
  simp only [V,real_inner_smul_left,← div_eq_inv_mul]
  convert (d.inner ℝ (hasDerivAt_const t e)).div dn hp.ne' using 1
  · rfl
  simp only [inner_zero_right,zero_add,real_inner_self_eq_norm_sq,he,slopeV]
  unfold H at hp ⊢
  field_simp

private theorem slopeV_lower (hm : 0 < m) {p e : Space} (he : ‖e‖ = 1)
    (hp : p ∈ closedBall 0 P) : m^2/(√(m^2+P^2))^3 ≤ slopeV m p e := by
  rw [mem_closedBall,dist_zero_right] at hp
  have a : ⟪p,e⟫^2 ≤ ‖p‖^2 := by
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) (by simpa [he] using abs_real_inner_le_norm p e) _
  refine div_le_div₀ ?_ ?_ (pow_pos (Hpos hm p) 3) ?_
  · rw [H,Real.sq_sqrt (by positivity)]
    nlinarith
  · rw [H,Real.sq_sqrt (by positivity)]
    linarith
  · exact pow_le_pow_left₀ (Hpos hm p).le
      (Real.sqrt_le_sqrt (add_le_add_right (pow_le_pow_left₀ (norm_nonneg _) hp 2) _)) _

/-- Uniform longitudinal expansion along all chords of the momentum ball. -/
theorem longitudinal (hm : 0 < m) (p e : Space) (he : ‖e‖ = 1) (s t : ℝ)
    (hs : p+s • e ∈ closedBall 0 P) (ht : p+t • e ∈ closedBall 0 P) :
    m^2/(√(m^2+P^2))^3 * |s-t| ≤ |⟪V m (p+s • e),e⟫ - ⟪V m (p+t • e),e⟫| := by
  wlog h : t ≤ s generalizing s t
  · rw [abs_sub_comm,abs_sub_comm ⟪_,_⟫]
    exact this t s ht hs (le_of_not_ge h)
  rcases h.eq_or_lt with rfl|h
  · simp
  obtain ⟨c,hc,hf⟩ := exists_hasDerivAt_eq_slope _ _ h
    (continuous_iff_continuousAt.mpr (fun t => (dV hm p e he t).continuousAt)).continuousOn
    (fun t _ => dV hm p e he t)
  have hc' : p+c • e ∈ closedBall 0 P := by
    have hc' : c ∈ segment ℝ t s := by rw [segment_eq_Icc h.le]; exact Ioo_subset_Icc_self hc
    obtain ⟨a,b,ha,hb,hab,rfl⟩ := hc'
    convert convex_closedBall (0 : Space) P ht hs ha hb hab using 1
    rw [smul_add,smul_add,smul_smul,smul_smul,smul_eq_mul,smul_eq_mul,add_smul,add_add_add_comm (a • p),← add_smul a b,hab,one_smul]
  have key := slopeV_lower hm he hc'
  rw [hf] at key
  rw [abs_of_pos (sub_pos.mpr h)]
  exact ((le_div_iff₀ (sub_pos.mpr h)).mp key).trans (le_abs_self _)

/-- Fourier transport symbol. -/
def symbol (m τ : ℝ) (k p : Space) := τ + ⟪V m p,k⟫

/-- Resonance region on a fixed compact momentum ball. -/
def slab (m P τ : ℝ) (k : Space) (η : ℝ) :=
  closedBall (0 : Space) P ∩ {p | |symbol m τ k p| ≤ η * (|τ| + ‖k‖)}

theorem slab_measurable (hm : 0 < m) (P τ : ℝ) (k : Space) (η : ℝ) :
    MeasurableSet (slab m P τ k η) := measurableSet_closedBall.inter
  (measurableSet_le (show Continuous (fun p => |symbol m τ k p|) from
    (continuous_const.add ((continuous_V hm).inner continuous_const)).abs).measurable measurable_const)

/-- Explicit linear sublevel estimate, including purely temporal frequencies. -/
theorem slab_volume (hm : 0 < m) {τ η : ℝ} {k : Space} (hp : 0 < |τ|+‖k‖)
    (hη : 0 ≤ η) (hη' : η ≤ 1/2) :
    volume (slab m P τ k η) ≤
      ENNReal.ofReal (2 * (8*η*(√(m^2+P^2))^3/m^2)) * volume (closedBall (0 : Space) (P+1)) := by
  by_cases ne : (slab m P τ k η).Nonempty
  swap
  · simp [Set.not_nonempty_iff_eq_empty.mp ne]
  obtain ⟨x,hx⟩ := ne
  have a : |τ| + ‖k‖ ≤ 4*‖k‖ := by
    have u : |τ| ≤ |symbol m τ k x| + |⟪V m x,k⟫| := by
      simpa [symbol] using abs_sub (symbol m τ k x) ⟪V m x,k⟫
    have w := (abs_real_inner_le_norm (V m x) k).trans
      (mul_le_of_le_one_left (norm_nonneg _) (V_bound hm x))
    have hx2 : |symbol m τ k x| ≤ η*(|τ|+‖k‖) := hx.2
    linarith [mul_le_mul_of_nonneg_right hη' hp.le]
  have pk : 0 < ‖k‖ := by linarith
  let e := ‖k‖⁻¹ • k
  have he : ‖e‖ = 1 := by simp [e,norm_smul,pk.ne']
  apply slice (slab_measurable hm P τ k η) inter_subset_left e he
  intro p s t hs ht
  have l := longitudinal hm p e he s t hs.1 ht.1
  have b : |⟪V m (p+s • e),e⟫ - ⟪V m (p+t • e),e⟫| ≤ 8*η := by
    have j := (abs_sub (symbol m τ k (p+s • e)) (symbol m τ k (p+t • e))).trans
      (add_le_add hs.2 ht.2)
    rw [symbol,symbol,add_sub_add_left_eq_sub] at j
    rw [show e = ‖k‖⁻¹ • k from rfl,real_inner_smul_right,real_inner_smul_right,
      ← mul_sub,abs_mul,abs_of_pos (inv_pos.mpr pk),inv_mul_le_iff₀ pk]
    unfold e at j
    linarith [mul_le_mul_of_nonneg_left a hη]
  have l' := l.trans b
  field_simp at l' ⊢
  linarith
