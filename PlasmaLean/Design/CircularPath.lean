/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularRegularity
public import PlasmaLean.Design.CircularIsolation
public import PlasmaLean.Theory.Circular.VaryingShift

/-! # Regularity and angular Jacobians along variable launch directions -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow
open PolynomialField Vacuum Design.RationalStellarator Real
open Set Harmonic Axis Filter
open scoped Topology

/-- Both observables are continuous on the whole bracket for sufficiently
small launches, uniformly in the choice of direction. -/
theorem path_regular {p : Poly} (g : Flow p π) (hh : IsHarmonic p) (hp : Seed.Fits p) :
    ∀ᶠ z in 𝓝 (0:Plane), ContinuousOn (fun t => ‖field p (t,g.u z t)‖) (Icc (-π) π) ∧
      ContinuousOn (fun t => ‖arc p (t,g.u z t)‖) (Icc (-π) π) := by
  have regular (F : ℝ × Plane → ℝ) (hf : ∀ t, ContDiffAt ℝ 2 F (t,0)) :
      ∀ᶠ z in 𝓝 (0:Plane), ContinuousOn (fun t => F (t,g.u z t)) (Icc (-π) π) := by
    let W := {w | ContDiffAt ℝ 2 F w}
    have sub : Icc (-π) π ×ˢ ({0} : Set Plane) ⊆ interior W := by
      rintro ⟨t,z⟩ ⟨_,hz⟩
      change z = 0 at hz
      subst z
      exact mem_interior_iff_mem_nhds.mpr ((hf t).eventually (by simp))
    obtain ⟨U,V,_,ho,hU,hV,hUV⟩ :=
      generalized_tube_lemma isCompact_Icc isCompact_singleton isOpen_interior sub
    obtain ⟨r,hr,hball⟩ := Metric.mem_nhds_iff.mp (ho.mem_nhds (hV (mem_singleton _)))
    filter_upwards [g.small hh hp r hr,g.solution] with z hz hs t ht
    have hmem : g.u z t ∈ V := hball (by simpa using hz t ht)
    have hF : ContDiffAt ℝ 2 F (t,g.u z t) := interior_subset (hUV ⟨hU ht,hmem⟩)
    exact (hF.continuousAt.comp (f := fun s => (s,g.u z s))
      (continuousAt_id.prodMk_nhds (hs.2 t ht).1.continuousAt)).continuousWithinAt
  exact (regular (magAt p) (fun t => (smooth_two hh hp t).2.1)).and
    (regular (arcAt p) (fun t => (smooth_two hh hp t).2.2))

/-- Multiplication by the alignment Jacobian preserves the uniform
expansion, with the cross term evaluated at the limiting direction. -/
theorem varying_jacobian {Z : ℝ → Plane} {v : Plane} {A : ℝ → ℝ → ℝ}
    {b d : Plane → ℝ → ℝ} {c : ℝ → ℝ}
    (hZ : Tendsto Z (𝓝[≠] 0) (𝓝 v))
    (hb : ∀ z, Continuous (b z)) (lb : ∀ t, Polar.Lin (fun z => b z t))
    (hd : ∀ z, Continuous (d z)) (ld : ∀ t, Polar.Lin (fun z => d z t))
    (hc : ContinuousOn c (Icc (-π) π))
    (ha : ∀ δ : ℝ, 0 < δ → ∀ᶠ e in 𝓝[≠] (0:ℝ), ∀ t ∈ Icc (-π) π,
      |(A e t-1-e*b (Z e) t)/e^2-c t| < δ)
    (δ : ℝ) (hδ : 0<δ) :
    ∀ᶠ e in 𝓝[≠] (0:ℝ), ∀ t ∈ Icc (-π) π,
      |(A e t*(1+e*d (Z e) t)-1-e*(b (Z e) t+d (Z e) t))/e^2-(c t+b v t*d v t)| < δ := by
  obtain ⟨M,hm⟩ := isCompact_Icc.exists_bound_of_continuousOn hc
  have cd := Align.joint hd ld
  have cb := Align.joint hb lb
  have cp := cb.mul cd
  have comp := (isCompact_closedBall v 1).prod (isCompact_Icc (a := -π) (b := π))
  have heps : 0 < δ/3 := by positivity
  obtain ⟨η,hη,h⟩ := Metric.uniformContinuousOn_iff.mp
    (comp.uniformContinuousOn_of_continuous cp.continuousOn) _ heps
  have small := Align.small_path hZ cd (show 0 < δ/3/(1+|M|) by positivity)
  filter_upwards [ha 1 one_pos, ha _ heps, small, self_mem_nhdsWithin,
    hZ.eventually (Metric.closedBall_mem_nhds v zero_lt_one),
    hZ.eventually (Metric.ball_mem_nhds v hη)] with e he he' es en hz hz' t ht
  let r := (A e t-1-e*b (Z e) t)/e^2
  have hr : |r| ≤ 1 + |M| := (norm_le_norm_sub_add r (c t)).trans
    (add_le_add (he t ht).le ((hm t ht).trans (le_abs_self M)))
  have bound : |e*d (Z e) t*r| < δ/3 := by
    rw [abs_mul]
    exact (mul_le_mul_of_nonneg_left hr (abs_nonneg _)).trans_lt
      ((lt_div_iff₀ (by positivity : 0 < 1+|M|)).mp (es t ht))
  have diff : |b (Z e) t*d (Z e) t-b v t*d v t| < δ/3 := by
    rw [← Real.dist_eq]
    apply h (Z e,t) ⟨hz,ht⟩ (v,t) ⟨Metric.mem_closedBall_self zero_le_one,ht⟩
    rw [Prod.dist_eq,max_lt_iff]
    exact ⟨hz',by simpa using hη⟩
  have nz : e ≠ 0 := en
  have heq : (A e t*(1+e*d (Z e) t)-1-e*(b (Z e) t+d (Z e) t))/e^2-(c t+b v t*d v t) =
      (r-c t)+e*d (Z e) t*r+(b (Z e) t*d (Z e) t-b v t*d v t) := by
    unfold r
    field_simp
    ring
  have hr' : |r-c t| < δ/3 := he' t ht
  rw [heq,abs_lt]
  constructor <;> linarith only [abs_lt.mp hr',abs_lt.mp bound,abs_lt.mp diff]

end PlasmaLean.Circular.Construction.Flow
