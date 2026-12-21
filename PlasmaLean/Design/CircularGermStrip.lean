/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularSlitSelection

/-! # A uniform strip for a periodic function holomorphic near the real plane -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.CoilControl.Newton
open Set Real Filter Topology

theorem periodic_strip {F : Angular} (pa : ∀ x y : ℂ, F (x+2*π,y) = F (x,y))
    (pu : ∀ x y : ℂ, F (x,y+2*π) = F (x,y))
    (localHol : ∀ z : ℝ × ℝ, ∀ᶠ w in 𝓝 (embedPoint z), DifferentiableAt ℂ F w) :
    ∃ r : ℝ, 0 < r ∧ ∀ w ∈ strip r, ContDiffAt ℂ 2 F w := by
  let K := Icc (0:ℝ) (2*π) ×ˢ Icc (0:ℝ) (2*π)
  let U := interior {w | DifferentiableAt ℂ F w}
  have hk : IsCompact (embedPoint '' K) :=
    (isCompact_Icc.prod isCompact_Icc).image (by unfold embedPoint; fun_prop)
  have sub : embedPoint '' K ⊆ U := by
    rintro _ ⟨z,_,rfl⟩
    exact mem_interior_iff_mem_nhds.mpr (localHol z)
  obtain ⟨_,r,pr,near⟩ := uniform_open hk (U := fun _ => U)
    (fun _ => isOpen_interior) monotone_const (fun x hx => ⟨0,sub hx⟩)
  have axis (x : ℂ) : dist x (x.re:ℂ) = |x.im| := by
    rw [Complex.dist_of_re_eq (by simp),Real.dist_eq,Complex.ofReal_im,sub_zero]
  have cell (z : Angles) (hz : z ∈ strip r) (h : (z.1.re,z.2.re) ∈ K) :
      DifferentiableAt ℂ F z := by
    have d : dist z (embedPoint (z.1.re,z.2.re)) ≤ r := by
      simp only [embedPoint,Prod.dist_eq,max_le_iff,axis]
      exact ⟨hz.1.le,hz.2.le⟩
    exact interior_subset (near _ (mem_image_of_mem _ h) _ d)
  have reduce (z : ℂ) (hz : |z.im| < r) :
      ∃ n : ℤ, (z-n • (2*(π:ℂ))).re ∈ Icc 0 (2*π) ∧ |(z-n • (2*(π:ℂ))).im| < r := by
    obtain ⟨n,hn,_⟩ := existsUnique_sub_zsmul_mem_Ico two_pi_pos z.re 0
    refine ⟨n,?_,?_⟩
    · simpa [zsmul_eq_mul] using Ico_subset_Icc_self hn
    · simpa [zsmul_eq_mul] using hz
  have hol (z : Angles) (hz : z ∈ strip r) : DifferentiableAt ℂ F z := by
    obtain ⟨m,hm,hx⟩ := reduce z.1 hz.1
    obtain ⟨n,hn,hy⟩ := reduce z.2 hz.2
    let shift : Angles → Angles := fun w => (w.1-m • (2*(π:ℂ)),w.2-n • (2*(π:ℂ)))
    have eq : F ∘ shift = F := by
      funext w
      have a : Function.Periodic (fun t => F (t,w.2)) (2*(π:ℂ)) := fun t => pa t w.2
      have b : Function.Periodic (fun t => F (w.1-m • (2*(π:ℂ)),t)) (2*(π:ℂ)) := pu _
      exact ((b.zsmul n).sub_eq w.2).trans ((a.zsmul m).sub_eq w.1)
    have d := (cell (shift z) ⟨hx,hy⟩ ⟨hm,hn⟩).comp (f := shift) z (by unfold shift; fun_prop)
    rwa [eq] at d
  obtain ⟨A,nn,h⟩ := bounded_periodic pr hol pa pu
  exact ⟨r/2,half_pos pr,fun w hw => (strip_analytic (half_pos pr) nn h w hw).contDiffAt⟩

end PlasmaLean.Circular.CoilControl.Newton
