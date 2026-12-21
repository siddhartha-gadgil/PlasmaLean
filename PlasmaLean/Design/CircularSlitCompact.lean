/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularSlitRoot

/-! # Uniform neighbourhoods over a real period cell -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.CoilControl.Newton
open Set Real Metric Topology

theorem uniform_open {E : Type} [MetricSpace E] {K : Set E} (hk : IsCompact K)
    {U : ℕ → Set E} (op : ∀ n, IsOpen (U n)) (mono : Monotone U)
    (cover : ∀ x ∈ K, ∃ n, x ∈ U n) :
    ∃ n : ℕ, ∃ r : ℝ, 0 < r ∧ ∀ x ∈ K, ∀ y : E, dist y x ≤ r → y ∈ U n := by
  obtain ⟨n,sub⟩ := hk.elim_directed_cover U op
    (fun x hx => mem_iUnion.mpr (cover x hx)) mono.directed_le
  obtain ⟨r,pr,inc⟩ := hk.exists_cthickening_subset_open (op n) sub
  exact ⟨n,r,pr,fun _ hx _ hy => inc (closedBall_subset_cthickening hx r hy)⟩

theorem uniform_strip {U : ℕ → Set (ℂ × Angles × State5)} (op : ∀ n, IsOpen (U n))
    (mono : Monotone U) (s : Angles → State5)
    (hs : ∀ z ∈ Icc (0:ℝ) (2*π) ×ˢ Icc (0:ℝ) (2*π), ContinuousAt s (embedPoint z))
    (cover : ∀ z ∈ Icc (0:ℝ) (2*π) ×ˢ Icc (0:ℝ) (2*π),
      ∃ n, ((0:ℂ),embedPoint z,s (embedPoint z)) ∈ U n) :
    ∃ n : ℕ, ∃ r : ℝ, 0 < r ∧ ∀ t : ℂ, ‖t‖ ≤ r → ∀ z ∈ strip r,
      (z.1.re,z.2.re) ∈ Icc (0:ℝ) (2*π) ×ˢ Icc (0:ℝ) (2*π) →
      ∀ v, dist v (s z) ≤ r → (t,z,v) ∈ U n := by
  let K := Icc (0:ℝ) (2*π) ×ˢ Icc (0:ℝ) (2*π)
  let E := ℂ × Angles × State5
  let base : ℝ × ℝ → E := fun z => (0,embedPoint z,0)
  let shift : E → E := fun p => (p.1,p.2.1,p.2.2 + s p.2.1)
  let W := fun n => interior (shift ⁻¹' U n)
  have hk : IsCompact (base '' K) :=
    (isCompact_Icc.prod isCompact_Icc).image (by unfold base embedPoint; fun_prop)
  have mw : Monotone W := fun _ _ h => interior_mono (preimage_mono (mono h))
  have cw : ∀ x ∈ base '' K, ∃ n, x ∈ W n := by
    rintro _ ⟨z,hz,rfl⟩
    obtain ⟨n,hn⟩ := cover z hz
    have c : ContinuousAt shift (base z) := by
      have a : ContinuousAt (fun p : E => s p.2.1) (base z) :=
        (hs z hz).comp (f := fun p : E => p.2.1) (by fun_prop)
      unfold shift
      fun_prop
    refine ⟨n,mem_interior_iff_mem_nhds.mpr (c ((op n).mem_nhds ?_))⟩
    simpa [base,shift] using hn
  obtain ⟨n,r,pr,h⟩ := uniform_open hk (fun _ => isOpen_interior) mw cw
  refine ⟨n,r,pr,?_⟩
  intro t ht z hz cell v hv
  have axis (x : ℂ) : dist x (x.re:ℂ) = |x.im| := by
    rw [Complex.dist_of_re_eq (by simp),Real.dist_eq,Complex.ofReal_im,sub_zero]
  have near : dist (t,z,v-s z) (base (z.1.re,z.2.re)) ≤ r := by
    simp only [base,embedPoint,Prod.dist_eq,max_le_iff,dist_zero_right,axis]
    exact ⟨ht,⟨hz.1.le,hz.2.le⟩,by rwa [← dist_eq_norm]⟩
  have mem : (t,z,v-s z) ∈ shift ⁻¹' U n :=
    interior_subset (h _ (mem_image_of_mem _ cell) _ near)
  simpa [mem_preimage,shift] using mem

end PlasmaLean.Circular.CoilControl.Newton
