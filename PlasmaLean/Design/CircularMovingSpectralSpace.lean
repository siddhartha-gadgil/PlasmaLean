/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.l2Space
public import Mathlib.Analysis.Normed.Lp.lpHolder
public import PlasmaLean.Design.CircularMovingRealTrials

/-! # Normalized Sobolev coordinates and compact loss of one derivative -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Frequency
open Set CoilControl

/-- Both faces in normalized real coordinates. -/
abbrev Spectral := lp (fun _ : Bool × FaceMode => ℝ) 2

/-- Return to unscaled Fourier coefficients at order s. -/
def physical (s : ℕ) (x : Spectral) (b : Bool) (k : FaceMode) :=
  x (b,k) / R k 0 ^ s

private theorem rp (k : FaceMode) : 0 < R k 0 := zero_lt_one.trans_le (one_le _ _)

section
variable {ι : Type} (k : ι → FaceMode)

/-- Losing one derivative multiplies normalized coordinates by the reciprocal frequency. -/
def loseOne : lp (fun _ : ι => ℝ) 2 →L[ℝ] lp (fun _ : ι => ℝ) 2 :=
  lp.mapCLM 2 (fun j => (R (k j) 0)⁻¹ • ContinuousLinearMap.id ℝ ℝ) zero_le_one (by
    intro j
    rw [norm_smul,ContinuousLinearMap.norm_id,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr (rp _)),
      mul_one]
    exact inv_le_one_of_one_le₀ (one_le _ _))

theorem loseOne_apply (x : lp (fun _ : ι => ℝ) 2) (j : ι) :
    loseOne k x j = (R (k j) 0)⁻¹ * x j := rfl

theorem loseOne_injective : Function.Injective (loseOne k) := by
  intro x y e
  ext j
  have h := congrArg (fun v : lp (fun _ : ι => ℝ) 2 => v j) e
  exact mul_left_cancel₀ (inv_ne_zero (rp (k j)).ne') h


/-- Approximate by truncating to finite frequency boxes. -/
theorem loseOne_compact (finite : ∀ S : Finset FaceMode, (k ⁻¹' (S : Set FaceMode)).Finite) :
    IsCompactOperator (loseOne k) := by
  classical
  let E := lp (fun _ : ι => ℝ) 2
  have cl : IsClosed {T : E →L[ℝ] E | IsCompactOperator T} :=
    isClosed_setOfPred_isCompactOperator
  apply cl.closure_subset
  rw [Metric.mem_closure_iff]
  intro ε pe
  let δ := ε/2
  have pd : 0 < δ := half_pos pe
  obtain ⟨n,hn⟩ := exists_nat_gt δ⁻¹
  let I := Finset.Icc (-(n:ℤ)) (n:ℤ)
  let S := (finite (I ×ˢ I)).toFinset
  have tail (i : ι) (hi : i ∉ S) : (R (k i) 0)⁻¹ ≤ δ := by
    rw [inv_le_comm₀ (rp _) pd]
    by_contra! h
    have t := h.trans hn
    simp only [R,Prod.fst_zero,Prod.snd_zero,Int.cast_zero,sub_zero] at t
    have a : |(k i).1| ≤ (n:ℤ) := by
      exact_mod_cast (show |((k i).1:ℝ)| ≤ n by linarith [abs_nonneg ((k i).2:ℝ)])
    have b : |(k i).2| ≤ (n:ℤ) := by
      exact_mod_cast (show |((k i).2:ℝ)| ≤ n by linarith [abs_nonneg ((k i).1:ℝ)])
    exact hi ((finite _).mem_toFinset.mpr (Finset.mem_product.mpr
      ⟨Finset.mem_Icc.mpr (abs_le.mp a),Finset.mem_Icc.mpr (abs_le.mp b)⟩))
  let A := fun i => (lp.evalCLM ℝ (fun _ : ι => ℝ) 2 i).comp (loseOne k)
  let B := lp.singleContinuousLinearMap ℝ (fun _ : ι => ℝ) 2
  let T : E →L[ℝ] E := ∑ i ∈ S, (B i).comp (A i)
  refine ⟨T,?_,?_⟩
  · change T ∈ compactOperator (RingHom.id ℝ) E E
    apply Submodule.sum_mem
    intro i _
    have cid : IsCompactOperator (id : ℝ → ℝ) :=
      isCompactOperator_id_iff_locallyCompactSpace.mpr inferInstance
    exact (cid.comp_clm (A i)).clm_comp (B i)
  have ev (x : E) (i : ι) : T x i = if i ∈ S then loseOne k x i else 0 := by
    unfold T
    rw [sum_apply,FunLike.coe_sum,Finset.sum_apply]
    exact Finset.sum_pi_single i (⇑(loseOne k x)) S
  rw [dist_eq_norm]
  apply lt_of_le_of_lt _ (half_lt_self pe)
  apply ContinuousLinearMap.opNorm_le_bound _ pd.le
  intro x
  rw [← abs_of_pos pd,← Real.norm_eq_abs,← norm_smul]
  apply lp.norm_mono (by norm_num)
  intro i
  rw [sub_apply,FunLike.coe_sub,Pi.sub_apply,ev]
  by_cases hi : i ∈ S
  · simp [hi]; positivity
  rw [ite_eq_right hi,sub_zero,loseOne_apply,norm_mul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr (rp _)),
    FunLike.coe_smul,Pi.smul_apply,norm_smul,Real.norm_eq_abs δ,abs_of_pos pd]
  exact mul_le_mul_of_nonneg_right (tail i hi) (norm_nonneg _)

end

/-- Compact loss of one derivative on one face. -/
theorem single_compact : IsCompactOperator (loseOne (id : FaceMode → FaceMode)) :=
  loseOne_compact _ (fun S => S.finite_toSet)

/-- The normalized inclusion on both interfaces. -/
def inclusion : Spectral →L[ℝ] Spectral := loseOne Prod.snd

theorem inclusion_compact : IsCompactOperator inclusion :=
  loseOne_compact Prod.snd (fun S =>
    ((finite_univ : (univ : Set Bool).Finite).prod S.finite_toSet).subset
      fun _ h => ⟨mem_univ _,h⟩)

theorem inclusion_injective : Function.Injective inclusion := loseOne_injective _

theorem inclusion_apply (x : Spectral) (j : Bool × FaceMode) :
    inclusion x j = (R j.2 0)⁻¹ * x j := rfl

theorem inclusion_physical (s : ℕ) (x : Spectral) (b : Bool) (k : FaceMode) :
    physical s (inclusion x) b k = physical (s+1) x b k := by
  rw [physical,physical,inclusion_apply,pow_succ]
  have p := rp k
  dsimp
  field_simp

/-- Synthesis of finite signed coefficients in normalized coordinates. -/
def build (s : ℕ) (S : Finset FaceMode) : (TwoFaces S → ℝ) →ₗ[ℝ] Spectral where
  toFun z := ∑ j ∈ (Finset.univ : Finset Bool) ×ˢ S,
    lp.single (E := fun _ : Bool × FaceMode => ℝ) 2 j (R j.2 0 ^ s * onFace z j.1 j.2)
  map_add' z w := by
    have e (b k) : onFace (z+w) b k = onFace z b k + onFace w b k := by
      unfold onFace
      split <;> simp
    simp only [e,mul_add,lp.single_add,Finset.sum_add_distrib]
  map_smul' c z := by
    have e (b k) : onFace (c • z) b k = c • onFace z b k := by
      unfold onFace
      split <;> simp
    simp only [e,RingHom.id_apply,Finset.smul_sum,← lp.single_smul,mul_smul_comm]

/-- Read physical coefficients on a finite trial space. -/
def readModes (s : ℕ) (S : Finset FaceMode) (x : Spectral) (j : TwoFaces S) :=
  physical s x j.1 j.2.val

theorem build_apply (s : ℕ) (S : Finset FaceMode) (z : TwoFaces S → ℝ)
    (b : Bool) (k : FaceMode) :
    build s S z (b,k) = R k 0 ^ s * onFace z b k := by
  simp only [build,LinearMap.coe_mk,AddHom.coe_mk,FunLike.coe_sum,Finset.sum_apply,
    lp.coeFn_single,Finset.sum_pi_single]
  by_cases hk : k ∈ S <;> simp [onFace,hk]

theorem physical_build (s : ℕ) (S : Finset FaceMode) (z : TwoFaces S → ℝ)
    (b : Bool) (k : FaceMode) :
    physical s (build s S z) b k = onFace z b k := by
  rw [physical,build_apply]
  have p := rp k
  field_simp

theorem read_build (s : ℕ) (S : Finset FaceMode) (z : TwoFaces S → ℝ) :
    readModes s S (build s S z) = z := by
  funext j
  rw [readModes,physical_build]
  simp [onFace,j.2.property]

/-- Exact trial norm in the folded frequency conventions. -/
theorem build_norm (s : ℕ) (S : Finset FaceMode) (z : TwoFaces S → ℝ) :
    ‖build s S z‖^2 = ∑ j, (R (tag S j) 0 ^ s * z j)^2 := by
  have h := lp.norm_sum_single (E := fun _ : Bool × FaceMode => ℝ) (p := 2)
    (by norm_num) (fun j => R j.2 0 ^ s * onFace z j.1 j.2)
    ((Finset.univ : Finset Bool) ×ˢ S)
  norm_num [Real.norm_eq_abs] at h
  apply h.trans
  rw [Finset.sum_product,Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro b _
  rw [← Finset.sum_attach S]
  simp [tag,fold_zero,onFace,mul_pow,abs_of_pos (rp _),sq_abs]

theorem inclusion_build (s : ℕ) (S : Finset FaceMode) (z : TwoFaces S → ℝ) :
    inclusion (build (s+1) S z) = build s S z := by
  ext ⟨b,k⟩
  rw [inclusion_apply,build_apply,build_apply,pow_succ]
  have p := rp k
  dsimp
  field_simp

theorem inclusion_build_norm (s : ℕ) (S : Finset FaceMode) (z : TwoFaces S → ℝ)
    (hs : 2 ≤ s) :
    ‖inclusion (build s S z)‖^2 = ∑ j, (weight s (tag S j) * z j)^2 := by
  obtain ⟨t,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : s ≠ 0)
  rw [inclusion_build,build_norm]
  simp [weight]

end PlasmaLean.Circular.Construction.Flow.Persist.Frequency
