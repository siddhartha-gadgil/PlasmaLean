/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import Mathlib.Analysis.Calculus.DSlope
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
public import Mathlib.Analysis.Calculus.ContDiff.Operations

/-!
# Fixing the first-order mirror displacement

A cubic polynomial in the angular parameter fixes the endpoints and
aligns both turning points to first order. Divided differences remove
the singularities of the resulting gap ratio.
-/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Align
open Set Real Filter
open scoped Topology Interval

/-- Endpoint-fixing cubic interpolating the two first-order displacements. -/
def shift (θ : ℝ) (S : ℝ → ℝ) (t : ℝ) : ℝ :=
  (π^2-t^2) * ((t+θ)*S θ + (t-θ)*S (-θ)) * ((π^2-θ^2)*(2*θ*sin θ))⁻¹

/-- The angular correction is linear in the gap variation. -/
theorem shift_linear (θ : ℝ) (S U : ℝ → ℝ) (a b t : ℝ) :
    shift θ (fun s => a*S s + b*U s) t = a*shift θ S t + b*shift θ U t := by
  unfold shift; ring

/-- The correction vanishes at both bracket endpoints. -/
theorem endpoints (θ : ℝ) (S : ℝ → ℝ) :
    shift θ S (-π) = 0 ∧ shift θ S π = 0 := by simp [shift]

/-- The cubic correction is smooth. -/
theorem smooth (θ : ℝ) (S : ℝ → ℝ) (n : WithTop ℕ∞) :
    ContDiff ℝ n (shift θ S) := by unfold shift; fun_prop

/-- Difference after first-order displacement. -/
def residual (θ : ℝ) (S : ℝ → ℝ) (t : ℝ) := S t - sin t * shift θ S t

private theorem roots {θ : ℝ} (ht : θ ∈ Ioo 0 π) (S : ℝ → ℝ) :
    residual θ S θ = 0 ∧ residual θ S (-θ) = 0 := by
  have hp := ht.1
  have hq : 0 < π^2-θ^2 := by nlinarith [ht.2,pi_pos]
  have hs := sin_pos_of_mem_Ioo ht
  unfold residual shift
  rw [sin_neg, neg_sq]
  constructor <;> field_simp <;> ring

private theorem cont {f : ℝ → ℝ} (hf : Differentiable ℝ f) (a : ℝ) :
    Continuous (dslope f a) := by
  apply continuous_iff_continuousAt.mpr
  intro x
  rcases eq_or_ne x a with rfl|h
  · exact continuousAt_dslope_same.mpr (hf x)
  exact (continuousAt_dslope_of_ne h).mpr (hf x).continuousAt

/-- Use the divided difference based at the mirror on the corresponding
half bracket. The two formulas agree at zero. -/
def ratio (θ : ℝ) (S : ℝ → ℝ) (t : ℝ) : ℝ :=
  let a := if t < 0 then -θ else θ
  dslope (residual θ S) a t / dslope cos a t

private theorem nonzero {θ a t : ℝ} (ht : θ ∈ Ioo 0 π)
    (ha : |a| = θ) (hb : |t| ≤ π) (ht' : |t| = θ → t = a) : dslope cos a t ≠ 0 := by
  by_cases he : t = a
  · rw [he, dslope_same, (hasDerivAt_cos a).deriv]
    rcases (abs_eq (by exact ht.1.le)).mp ha with h|h <;>
      simp [h,(sin_pos_of_mem_Ioo ht).ne']
  intro hz
  have h := sub_smul_dslope cos a t
  rw [hz,smul_zero] at h
  apply he
  apply ht'
  rw [← ha]
  apply strictAntiOn_cos.injOn ⟨abs_nonneg _,hb⟩ ⟨abs_nonneg _,ha ▸ ht.2.le⟩
  rw [cos_abs,cos_abs]
  exact sub_eq_zero.mp h.symm

private theorem quotient {θ t a : ℝ} (S : ℝ → ℝ) (ht : t ≠ a) :
    dslope (residual θ S) a t / dslope cos a t =
    (residual θ S t - residual θ S a) / (cos t - cos a) := by
  rw [dslope_of_ne _ ht, dslope_of_ne _ ht,slope_def_field,slope_def_field]
  exact div_div_div_cancel_right₀ (sub_ne_zero.mpr ht) _ _

/-- The first variation after alignment is the original cosine gap times
a continuous coefficient on the whole closed bracket. -/
theorem factor {θ : ℝ} (ht : θ ∈ Ioo 0 π) (S : ℝ → ℝ) (hs : Differentiable ℝ S) :
    ContinuousOn (ratio θ S) (Icc (-π) π) ∧
    ∀ t ∈ Icc (-π) π, S t - sin t * shift θ S t = (cos t - cos θ) * ratio θ S t := by
  have hr : Differentiable ℝ (residual θ S) :=
    hs.sub (differentiable_sin.mul ((smooth θ S 1).differentiable one_ne_zero))
  have hc (a : ℝ) := (cont hr a).continuousOn (s := Icc (-π) π)
  have hd (a : ℝ) := (cont differentiable_cos a).continuousOn (s := Icc (-π) π)
  have hneg {t : ℝ} (h : t ∈ Icc (-π) 0) : dslope cos (-θ) t ≠ 0 := by
    apply nonzero ht (by simp [abs_of_pos ht.1])
    · rw [abs_of_nonpos h.2]; linarith [h.1]
    · rw [abs_of_nonpos h.2]; intro he; linarith
  have hpos {t : ℝ} (h : t ∈ Icc 0 π) : dslope cos θ t ≠ 0 :=
    nonzero ht (abs_of_pos ht.1) (by rw [abs_of_nonneg h.1]; exact h.2)
      (by rw [abs_of_nonneg h.1]; exact id)
  constructor
  · rw [← Icc_union_Icc_eq_Icc (neg_nonpos.mpr pi_pos.le) pi_pos.le]
    apply ContinuousOn.union_of_isClosed _ _ isClosed_Icc isClosed_Icc
    · have hsub : Icc (-π) 0 ⊆ Icc (-π) π := Icc_subset_Icc_right pi_pos.le
      apply (((hc (-θ)).mono hsub).div ((hd (-θ)).mono hsub) (fun _ h => hneg h)).congr
      intro t h
      rcases h.2.eq_or_lt with he|he
      · subst t
        simp only [Pi.div_apply,ratio,lt_self_iff_false,ite_false]
        rw [quotient S ht.1.ne, quotient S (by linarith [ht.1] : (0:ℝ) ≠ -θ),
          (roots ht S).1, (roots ht S).2,cos_neg]
      simp only [Pi.div_apply,ratio,he,ite_true]
    · have hsub : Icc 0 π ⊆ Icc (-π) π := Icc_subset_Icc_left (neg_nonpos.mpr pi_pos.le)
      apply (((hc θ).mono hsub).div ((hd θ).mono hsub) (fun _ h => hpos h)).congr
      intro t h
      simp only [Pi.div_apply,ratio,not_lt.mpr h.1,ite_false]
  · intro t h
    let a := if t < 0 then -θ else θ
    have ha : cos a = cos θ ∧ residual θ S a = 0 ∧ dslope cos a t ≠ 0 := by
      unfold a
      split
      · exact ⟨cos_neg θ,(roots ht S).2,hneg ⟨h.1,by linarith⟩⟩
      · exact ⟨rfl,(roots ht S).1,hpos ⟨by linarith,h.2⟩⟩
    change residual θ S t = (cos t - cos θ) *
      (dslope (residual θ S) a t / dslope cos a t)
    rw [← ha.1, ← sub_smul_dslope cos a t,smul_eq_mul,mul_assoc,
      mul_div_cancel₀ _ ha.2.2,← smul_eq_mul, sub_smul_dslope,ha.2.1,sub_zero]

/-- Small shifts stay in the physical bracket. -/
theorem maps (θ : ℝ) (S : ℝ → ℝ) :
    ∀ᶠ e in 𝓝 (0:ℝ), MapsTo (fun t => t+e*shift θ S t) (Icc (-π) π) (Icc (-π) π) := by
  have hc := (smooth θ S 1).continuous_deriv le_rfl
  obtain ⟨M,hM⟩ := (isCompact_Icc (a := -π) (b := π)).exists_bound_of_continuousOn hc.continuousOn
  have hsmall : ∀ᶠ e in 𝓝 (0:ℝ), |e| * M < 1 :=
    (show ContinuousAt (fun e : ℝ => |e| * M) 0 by fun_prop).eventually (gt_mem_nhds (by simp))
  filter_upwards [hsmall] with e he
  let φ := fun t => t+e*shift θ S t
  let J := fun t => 1+e*deriv (shift θ S) t
  have hd (t : ℝ) : HasDerivAt φ (J t) t :=
    (hasDerivAt_id' t).fun_add ((((smooth θ S 1).differentiable one_ne_zero t).hasDerivAt).const_mul e)
  have hp (t) (ht : t ∈ Icc (-π) π) : 0 < J t := by
    have hm := mul_le_mul_of_nonneg_left (hM t ht) (abs_nonneg e)
    rw [Real.norm_eq_abs,←abs_mul] at hm
    unfold J
    linarith [(abs_lt.mp (hm.trans_lt he)).1]
  have hmono : StrictMonoOn φ (Icc (-π) π) := by
    apply strictMonoOn_of_deriv_pos (convex_Icc _ _) (fun t _ => (hd t).continuousAt.continuousWithinAt)
    rw [interior_Icc]
    intro t ht
    rw [(hd t).deriv]
    exact hp t (Ioo_subset_Icc_self ht)
  have hleft : φ (-π) = -π := by simp [φ,(endpoints θ S).1]
  have hright : φ π = π := by simp [φ,(endpoints θ S).2]
  have hmap : φ '' [[-π,π]] ⊆ Icc (-π) π := by
    rw [uIcc_of_le (by linarith [pi_pos] : -π ≤ π)]
    rintro _ ⟨x,hx,rfl⟩
    have hl := hmono.monotoneOn (left_mem_Icc.mpr (hx.1.trans hx.2)) hx hx.1
    have hr := hmono.monotoneOn hx (right_mem_Icc.mpr (hx.1.trans hx.2)) hx.2
    exact ⟨by rwa [hleft] at hl,by rwa [hright] at hr⟩
  intro t ht
  exact hmap ⟨t,by rwa [uIcc_of_le (by linarith [pi_pos] : -π ≤ π)],rfl⟩

/-- Small changes of coordinate preserve all continuous integrals on the
bracket when the density includes the angular Jacobian. -/
theorem transport (θ : ℝ) (S : ℝ → ℝ) :
    ∀ᶠ e in 𝓝 (0:ℝ), ∀ f : ℝ → ℝ, ContinuousOn f (Icc (-π) π) →
      (∫ t in -π..π, f (t+e*shift θ S t)*(1+e*deriv (shift θ S) t)) = ∫ t in -π..π, f t := by
  have hc := (smooth θ S 1).continuous_deriv le_rfl
  filter_upwards [maps θ S] with e he
  let φ := fun t => t+e*shift θ S t
  let J := fun t => 1+e*deriv (shift θ S) t
  have hd (t : ℝ) : HasDerivAt φ (J t) t :=
    (hasDerivAt_id' t).fun_add ((((smooth θ S 1).differentiable one_ne_zero t).hasDerivAt).const_mul e)
  have hleft : φ (-π) = -π := by simp [φ,(endpoints θ S).1]
  have hright : φ π = π := by simp [φ,(endpoints θ S).2]
  have hmap : φ '' [[-π,π]] ⊆ Icc (-π) π := by
    rw [uIcc_of_le (by linarith [pi_pos] : -π ≤ π)]
    exact he.image_subset
  intro f hf
  have hv := intervalIntegral.integral_comp_mul_deriv' (a := -π) (b := π) (fun t _ => hd t)
    (show ContinuousOn J [[-π,π]] from (continuous_const.add (continuous_const.mul hc)).continuousOn)
    (hf.mono hmap)
  rw [hleft,hright] at hv
  exact hv

end PlasmaLean.Circular.Align
