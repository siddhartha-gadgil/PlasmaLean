/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingSpectralSpace

/-! # Density of finite square truncations in the normalized Hilbert space -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Frequency
open Set Filter Topology

/-- A symmetric box of signed Fourier modes, including the constant term. -/
def square (n : ℕ) : Finset FaceMode :=
  Finset.Icc (-(n:ℤ)) n ×ˢ Finset.Icc (-(n:ℤ)) n

theorem square_symm (n : ℕ) (k : FaceMode) (h : k ∈ square n) : -k ∈ square n := by
  simp only [square,Finset.mem_product,Finset.mem_Icc,Prod.fst_neg,Prod.snd_neg] at h ⊢
  omega

theorem square_mono : Monotone square := by
  intro m n h k hk
  simp only [square,Finset.mem_product,Finset.mem_Icc] at hk ⊢
  omega

theorem mem_square (k : FaceMode) : ∃ n, k ∈ square n := by
  refine ⟨k.1.natAbs + k.2.natAbs,?_⟩
  simp only [square,Finset.mem_product,Finset.mem_Icc]
  omega

/-- Both faces use the same square. -/
def trials (s n : ℕ) : Submodule ℝ Spectral := LinearMap.range (build s (square n))

theorem trials_finite (s n : ℕ) : FiniteDimensional ℝ (trials s n) := by
  unfold trials
  infer_instance

/-- Normalization cancels on every retained mode. -/
theorem build_read_apply (s : ℕ) (S : Finset FaceMode) (x : Spectral)
    (b : Bool) (k : FaceMode) :
    build s S (readModes s S x) (b,k) = if k ∈ S then x (b,k) else 0 := by
  rw [build_apply]
  have p : 0 < R k 0 := zero_lt_one.trans_le (one_le _ _)
  by_cases hk : k ∈ S
  · simp [onFace,hk,readModes,physical]
    field_simp
  · simp [onFace,hk]

theorem trials_mono (s : ℕ) : Monotone (trials s) := by
  rintro n m h _ ⟨z,rfl⟩
  refine ⟨readModes s (square m) (build s (square n) z),?_⟩
  ext ⟨b,k⟩
  rw [build_read_apply]
  split
  · rfl
  · next hk =>
      have hn : k ∉ square n := fun h' => hk (square_mono h h')
      simp [build_apply,onFace,hn]

/-- Norm convergence follows from unconditional convergence of the coordinate
series, since the finite boxes eventually contain any prescribed finite set. -/
theorem truncation_tendsto (s : ℕ) (x : Spectral) :
    Tendsto (fun n => build s (square n) (readModes s (square n) x)) atTop (𝓝 x) := by
  let T := fun n => (Finset.univ : Finset Bool) ×ˢ square n
  have mono : Monotone T := by
    intro n m h
    exact Finset.product_subset_product (Finset.Subset.refl _) (square_mono h)
  have cofinal : Tendsto T atTop atTop := by
    apply mono.tendsto_atTop_finset
    rintro ⟨b,k⟩
    obtain ⟨n,hn⟩ := mem_square k
    exact ⟨n,Finset.mem_product.mpr ⟨Finset.mem_univ _,hn⟩⟩
  have h := (lp.hasSum_single (by norm_num) x).comp cofinal
  apply h.congr'
  filter_upwards with n
  ext ⟨b,k⟩
  simp only [Function.comp_apply,FunLike.coe_sum,Finset.sum_apply,lp.coeFn_single,Finset.sum_pi_single,build_read_apply]
  simp [T]

theorem trials_dense (s : ℕ) : Dense (⋃ n, (trials s n : Set Spectral)) := by
  intro x
  exact mem_closure_of_tendsto (truncation_tendsto s x)
    (Eventually.of_forall fun n => mem_iUnion.mpr ⟨n,_,rfl⟩)

end PlasmaLean.Circular.Construction.Flow.Persist.Frequency
