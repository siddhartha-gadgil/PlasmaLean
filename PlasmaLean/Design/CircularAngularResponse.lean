/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularStrongResponse

/-! # Unweighted first variation and exceptional angular area -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow
open PolynomialField Vacuum Design.RationalStellarator Real Rotation
open Set Harmonic Axis Filter MeasureTheory Control
open scoped Topology

variable {p : Poly}

open Fields Forms Contract
open scoped RealInnerProductSpace


variable {K B X Y O : ℝ × ℝ → Space} {w : ℝ × ℝ → ℝ} {m a b t ι : ℝ}


variable {δ : ℝ} {Z : ℝ → ℝ × ℝ → Space}

/-- Squared pointwise error in the difference quotient. -/
def responseError (O B X : ℝ × ℝ → Space) (t : ℝ) (q : ℝ × ℝ) :=
  ‖t⁻¹ • (O q - B q) - X q‖^2

theorem unweight_response (pd : 0 < δ) (cw : Continuous w) (lb : ∀ q, δ ≤ w q)
    (ht : 0 < t) (hi : Integrable (responseDensity w O B X t) angleCell) :
    Integrable (responseError O B X t) angleCell ∧
      (∫ q, responseError O B X t q ∂angleCell) ≤
        ((∫ q, responseDensity w O B X t q ∂angleCell) / t^2) / δ := by
  have pw (q) := pd.trans_le (lb q)
  have eq (q) : responseDensity w O B X t q / t^2 = w q * responseError O B X t q := by
    have e : O q - B q - t • X q = t • (t⁻¹ • (O q - B q) - X q) := by
      rw [smul_sub,smul_inv_smul₀ ht.ne']
    rw [responseDensity,responseError,e,norm_smul,mul_pow,Real.norm_of_nonneg ht.le]
    field_simp
  have h : Integrable (fun q => w q * responseError O B X t q) angleCell := by
    exact (hi.div_const (t^2)).congr (Eventually.of_forall eq)
  have i := h.bdd_mul (f := fun q => (w q)⁻¹) (c := δ⁻¹)
    cw.measurable.inv.aestronglyMeasurable (Eventually.of_forall fun q => by
      rw [Real.norm_of_nonneg (inv_nonneg.mpr (pw q).le)]
      simpa only [one_div] using one_div_le_one_div_of_le pd (lb q))
  have ir : Integrable (responseError O B X t) angleCell :=
    i.congr (Eventually.of_forall fun q => inv_mul_cancel_left₀ (pw q).ne' _)
  refine ⟨ir,?_⟩
  rw [← integral_div,← integral_div]
  apply integral_mono ir ((hi.div_const _).div_const _)
  intro q
  dsimp only
  rw [eq,le_div_iff₀ pd,mul_comm]
  exact mul_le_mul_of_nonneg_right (lb q) (sq_nonneg _)

def exceptionalArea (O B : ℝ × ℝ → Space) (ε : ℝ) :=
  angleCell.real {q | ε ≤ ‖O q - B q‖}

private theorem area_estimate (pd : 0 < δ) (lb : ∀ q, δ ≤ w q)
    (hi : Integrable (responseDensity w O B X t) angleCell)
    {ε : ℝ} (pe : 0 < ε) (small : ∀ q, ‖t • X q‖ ≤ ε/2) :
    exceptionalArea O B ε ≤ (∫ q, responseDensity w O B X t q ∂angleCell) / (δ*(ε/2)^2) := by
  have pos : 0 < δ*(ε/2)^2 := by positivity
  rw [le_div_iff₀ pos,mul_comm]
  apply le_trans _ (mul_meas_ge_le_integral_of_nonneg
    (Eventually.of_forall fun q => mul_nonneg (pd.le.trans (lb q)) (sq_nonneg _)) hi (δ*(ε/2)^2))
  apply mul_le_mul_of_nonneg_left _ pos.le
  refine measureReal_mono ?_
  intro q hq
  change ε ≤ ‖O q - B q‖ at hq
  have le : ε/2 ≤ ‖O q - B q - t • X q‖ := by
    linarith [norm_sub_norm_le (O q - B q) (t • X q),small q]
  exact mul_le_mul (lb q) (pow_le_pow_left₀ (by positivity) le 2) (sq_nonneg _) (pd.le.trans (lb q))

def unitField (O : ℝ × ℝ → Space) (q : ℝ × ℝ) := ‖O q‖⁻¹ • O q

private theorem unit_change (v u : Space) :
    ‖u‖ * ‖‖v‖⁻¹ • v - ‖u‖⁻¹ • u‖ ≤ 2*‖v-u‖ := by
  by_cases hu : u = 0
  · simp [hu]
  by_cases hv : v = 0
  · simp [hv,norm_smul]
    nlinarith [mul_inv_cancel₀ (norm_ne_zero_iff.mpr hu),norm_nonneg u]
  have e : ‖u‖ • (‖v‖⁻¹ • v - ‖u‖⁻¹ • u) =
      (‖u‖-‖v‖) • (‖v‖⁻¹ • v) + (v-u) := by
    rw [sub_smul,smul_sub,smul_inv_smul₀ (norm_ne_zero_iff.mpr hv),
      smul_inv_smul₀ (norm_ne_zero_iff.mpr hu)]
    abel
  have n : ‖‖v‖⁻¹ • v‖ = 1 := by
    rw [norm_smul,Real.norm_of_nonneg (by positivity),inv_mul_cancel₀ (norm_ne_zero_iff.mpr hv)]
  have h := norm_add_le ((‖u‖-‖v‖) • (‖v‖⁻¹ • v)) (v-u)
  rw [← e,norm_smul,Real.norm_of_nonneg (norm_nonneg _),norm_smul,n,Real.norm_eq_abs] at h
  linarith [abs_norm_sub_norm_le u v,norm_sub_rev u v]

theorem IrrationalTorus.angular_response {R z : ℝ → ℝ → ℝ} (h : IrrationalTorus p R z ι)
    (hh : IsHarmonic p) :
    let K := torusMap R z
    let B := target p ∘ K
    ∃ (X : ℝ × ℝ → Space) (a : ℝ), TraceForm K X 13 a ∧ (∀ q, ⟪X q,B q⟫ = 1) ∧
      ∀ Z : ℝ → ℝ × ℝ → Space, (∀ t, 0 < t → CriticalField K B t (Z t)) →
        (∀ t, 0 < t → Integrable (responseError (Z t) B X t) angleCell) ∧
        Tendsto (fun t => ∫ q, responseError (Z t) B X t q ∂angleCell) (𝓝[>] 0) (𝓝 0) ∧
        ∀ ε : ℝ, 0 < ε →
          Tendsto (fun t => exceptionalArea (unitField (Z t)) (unitField B) ε / t^2)
            (𝓝[>] 0) (𝓝 0) := by
  intro K B
  obtain ⟨w,X,δ,a,pd,cw,x,data,all,lim⟩ := h.strong_response hh
  have lb := fun q => (data q).1
  have dot : ∀ q, ⟪X q,B q⟫ = 1 := fun q => (data q).2.2
  refine ⟨X,a,x,dot,?_⟩
  intro Z hz
  have hi := fun t ht => (all t _ (hz t ht) ht).1
  have e := fun t ht => unweight_response pd cw.continuous lb ht (hi t ht)
  refine ⟨fun t ht => (e t ht).1,?_,?_⟩
  · have endpt := (lim Z hz).div_const δ
    rw [zero_div] at endpt
    refine squeeze_zero' (Eventually.of_forall fun t => integral_nonneg (fun q => sq_nonneg _))
      ?_ endpt
    filter_upwards [self_mem_nhdsWithin] with t ht
    exact (e t ht).2
  intro ε pe
  obtain ⟨M,pm,bd⟩ := periodic_bound x.1.continuous x.2.1 x.2.2.1
  let r := ε/(2*√M)
  have rp : 0 < r := by unfold r; positivity
  have bx (q) : ‖X q‖ ≤ √M := Real.le_sqrt_of_sq_le (bd q)
  have endpt := (lim Z hz).div_const (δ*(r/2)^2)
  rw [zero_div] at endpt
  refine squeeze_zero' (Eventually.of_forall fun t => div_nonneg measureReal_nonneg (sq_nonneg _))
    ?_ endpt
  have near := Ioo_mem_nhdsGT (show 0 < r/2/√M by positivity)
  filter_upwards [near] with t ht
  have small (q) : ‖t • X q‖ ≤ r/2 := by
    rw [norm_smul,Real.norm_of_nonneg ht.1.le]
    exact (mul_le_mul_of_nonneg_left (bx q) ht.1.le).trans
      ((lt_div_iff₀ (Real.sqrt_pos.mpr pm)).mp ht.2).le
  rw [div_right_comm _ (t^2) (δ*(r/2)^2)]
  apply div_le_div_of_nonneg_right _ (sq_nonneg _)
  apply le_trans _ (area_estimate pd lb (hi t ht.1) rp small)
  refine measureReal_mono ?_
  intro q hq
  change ε ≤ ‖unitField (Z t) q - unitField B q‖ at hq
  change r ≤ ‖Z t q-B q‖
  have c := real_inner_le_norm (X q) (B q)
  rw [dot] at c
  have l := c.trans (mul_le_mul_of_nonneg_right (bx q) (norm_nonneg _))
  have u := (mul_le_mul_of_nonneg_left hq (norm_nonneg _)).trans (unit_change (Z t q) (B q))
  apply (div_le_iff₀ (by positivity : 0 < 2*√M)).mpr
  linarith [mul_le_mul_of_nonneg_right l pe.le,
    mul_le_mul_of_nonneg_left u (Real.sqrt_nonneg M)]

end PlasmaLean.Circular.Construction.Flow
