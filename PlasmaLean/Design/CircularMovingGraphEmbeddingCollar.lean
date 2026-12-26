/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphResponse

/-! # An embedded meridional collar for a curved interface -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.CurvedFace
open Filter Topology



open Set Fields Real Forms Metric CoilControl CoilControl.SmoothBoundary
open scoped NNReal RealInnerProductSpace

variable (i : CurvedFace)

/-- Collar with azimuth held fixed. Its transverse coordinate has normal rate one. -/
def merTube (p : BoxPoint) : Space := i.toTestFace.map p.2 + p.1 • i.meridional p.2

theorem merTube_zero (q : Plane) : i.merTube (0,q) = i.toTestFace.map q := by
  simp [merTube]

private theorem merTube_shift (q p : Plane) (h : i.toTestFace.map q = i.toTestFace.map p) :
    ∃ d : Plane, q+d = p ∧ ∀ t z, i.merTube (t,z+d) = i.merTube (t,z) := by
  obtain ⟨m,n,e⟩ := i.emb.injective q p h
  refine ⟨_,e.symm,?_⟩
  intro t z
  have pk := periodic_add_int i.emb.periodicTorus.torusMap_add_θ
    i.emb.periodicTorus.torusMap_add_φ z m n
  have pm := periodic_add_int (f := i.meridional)
    (fun ⟨a,b⟩ => by simpa using i.meridional_first a b)
    (fun ⟨a,b⟩ => by simpa using i.meridional_second a b) z m n
  simp only [merTube,TestFace.map,pk,pm]

variable (pos : ∀ a u, 0 < i.R a u)
include pos

theorem merTube_smooth : ContDiff ℝ 1 i.merTube :=
  (i.ak.contDiff.comp contDiff_snd).add
    (contDiff_fst.smul ((i.meridional_smooth pos).comp contDiff_snd))

theorem merTube_immersion (q : Plane) :
    Function.Injective (fderiv ℝ i.merTube (0,q)) := by
  have dk := (i.ak q trivial).differentiableAt.hasFDerivAt.comp ((0:ℝ),q)
    (hasFDerivAt_snd (𝕜 := ℝ))
  have dm := ((i.meridional_smooth pos (n := 1)).differentiable one_ne_zero q).hasFDerivAt.comp
    ((0:ℝ),q) (hasFDerivAt_snd (𝕜 := ℝ))
  have dt := dk.add ((hasFDerivAt_fst (𝕜 := ℝ)).smul dm)
  have form (v : BoxPoint) : fderiv ℝ i.merTube (0,q) v =
      fderiv ℝ i.toTestFace.map q v.2 + v.1 • i.meridional q := by
    rw [show fderiv ℝ i.merTube (0,q) = _ from dt.fderiv]
    simp [TestFace.map]
  intro v w eq
  rw [form,form] at eq
  have e := congrArg (fun y => ⟪y,i.N q⟫) eq
  simp only [inner_add_left,i.normal,real_inner_smul_left,i.meridional_normal,
    zero_add,mul_one] at e
  rw [e] at eq
  exact Prod.ext e (i.emb.immersion q (add_right_cancel eq))

private theorem merTube_local (q : Plane) : ∃ U ∈ 𝓝 ((0:ℝ),q), InjOn i.merTube U := by
  let A := fderiv ℝ i.merTube (0,q)
  obtain ⟨N,hn,low⟩ := A.toLinearMap.injective_iff_antilipschitz.mp (i.merTube_immersion pos q)
  have d : HasStrictFDerivAt i.merTube A (0,q) :=
    (i.merTube_smooth pos).contDiffAt.hasStrictFDerivAt
      (((i.merTube_smooth pos).differentiable one_ne_zero _).hasFDerivAt) one_ne_zero
  obtain ⟨U,hu,app⟩ := d.approximates_deriv_on_nhds
    (Or.inr (by positivity : 0 < (2*N:ℝ≥0)⁻¹))
  have pn : 0 < (N:ℝ) := by exact_mod_cast hn
  refine ⟨U,hu,?_⟩
  intro x hx y hy e
  have a := app x hx y hy
  simp only [e,sub_self,zero_sub,norm_neg,NNReal.coe_inv,NNReal.coe_mul,NNReal.coe_ofNat] at a
  have b : ‖x-y‖ ≤ N * ‖A (x-y)‖ := by
    rw [map_sub,← dist_eq_norm,← dist_eq_norm]
    exact low.le_mul_dist x y
  have c := b.trans (mul_le_mul_of_nonneg_left a pn.le)
  field_simp at c
  exact sub_eq_zero.mp (norm_le_zero_iff.mp (by linarith))

/-- A single width works on every copy of the angular cell. -/
theorem merTube_band :
    ∃ δ : ℝ, 0 < δ ∧
      (∀ r : ℝ, |r| < δ → ∀ q, Function.Injective (fderiv ℝ i.merTube (r,q))) ∧
      ∀ r s : ℝ, |r| < δ → |s| < δ → ∀ q p, i.merTube (r,q) = i.merTube (s,p) →
        r = s ∧ i.toTestFace.map q = i.toTestFace.map p := by
  have c := i.merTube_smooth pos
  have shift (q p : Plane) (h : i.merTube (0,q) = i.merTube (0,p)) :
      ∃ d : Plane, q+d=p ∧ ∀ t z, i.merTube (t,z+d) = i.merTube (t,z) :=
    i.merTube_shift q p (by simpa only [merTube_zero] using h)
  obtain ⟨a,pa,sep⟩ := uniform_separation c.continuous (i.merTube_local pos) shift
  let D := {x | Function.Injective (fderiv ℝ i.merTube x)}
  have op : IsOpen D :=
    ContinuousLinearMap.isOpen_injective.preimage (c.continuous_fderiv one_ne_zero)
  have sub : ({0} : Set ℝ) ×ˢ angularCell ⊆ D := by
    rintro ⟨r,q⟩ ⟨hr,_⟩
    change r = 0 at hr
    subst r
    exact i.merTube_immersion pos q
  have cp : IsCompact angularCell := isCompact_Icc.prod isCompact_Icc
  obtain ⟨u,v,ou,_,hu,hv,inc⟩ := generalized_tube_lemma isCompact_singleton cp op sub
  obtain ⟨b,pb,near⟩ := Metric.mem_nhds_iff.mp (ou.mem_nhds (hu (mem_singleton _)))
  have reduce (q : Plane) : ∃ p ∈ angularCell, ∃ d : Plane, p+d=q ∧
      ∀ t z, i.merTube (t,z+d) = i.merTube (t,z) := by
    obtain ⟨p,hp,e⟩ := i.tube_cell 0 q
    exact ⟨p,hp,i.merTube_shift p q (by simpa [tube,ray] using e)⟩
  refine ⟨min a b,lt_min pa pb,?_,?_⟩
  · intro r hr q
    obtain ⟨p,hp,d,rfl,per⟩ := reduce q
    have trans : (fun x : BoxPoint => i.merTube (x+(0,d))) = i.merTube := by
      funext ⟨t,z⟩
      simpa using per t z
    rw [show (r,p+d) = (r,p)+((0:ℝ),d) by simp,← fderiv_comp_add_right,trans]
    exact inc ⟨near (by simpa [Metric.mem_ball,Real.dist_eq] using (lt_min_iff.mp hr).2),hv hp⟩
  intro r s hr hs q p e
  obtain ⟨x,hx,d,rfl,per⟩ := reduce q
  obtain ⟨y,hy,f,rfl,per'⟩ := reduce p
  rw [per,per'] at e
  have h := sep r s (lt_min_iff.mp hr).1 (lt_min_iff.mp hs).1 x hx y hy e
  rw [← i.merTube_zero,← i.merTube_zero (y+f),per,per']
  exact h

end PlasmaLean.Circular.Construction.Flow.Persist.CurvedFace
