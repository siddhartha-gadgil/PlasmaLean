/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularWallSectionChart
public import PlasmaLean.Design.CircularWallSectionLocal

/-! # Uniform embedding of the section chart modulo the angular period -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist
open Set Fields Real Axis
open PolynomialField Vacuum Design.RationalStellarator Rotation
open Harmonic Control Forms Contract
open PlasmaLean.Circular.CoilControl.Newton

open scoped ComplexConjugate

open MeasureTheory


open Filter Topology RotationSeries Metric
namespace ClockFace
variable (i : ClockFace)

theorem section_center {x y : ℝ} (h : i.sectionChart (x,0) = i.sectionChart (y,0)) :
    ∃ n : ℤ, ((y,0):Plane) = (x,0) + n • ((2*π,0):Plane) := by
  rw [i.sectionChart_zero,i.sectionChart_zero] at h
  have e : i.toTestFace.map (x,0) = i.toTestFace.map (y,0) := by
    rw [← i.sectionCurve_point,← i.sectionCurve_point]
    exact congrArg (fun p => point (0,p)) h
  obtain ⟨n,_,eq⟩ := i.emb.injective _ _ e
  refine ⟨n,Prod.ext ?_ (by simp)⟩
  simpa [zsmul_eq_mul,mul_comm] using congrArg Prod.fst eq

theorem section_embedding : ∃ r : ℝ, 0 < r ∧ ∀ x ∈ flatBand r, ∀ y ∈ flatBand r,
    i.sectionChart x = i.sectionChart y → ∃ n : ℤ, y = x + n • ((2*π,0):Plane) := by
  let k := ((2*π,0):Plane)
  let C := i.sectionChart
  have per : Function.Periodic C k := i.sectionChart_period
  have c : Continuous C := i.sectionChart_analytic.continuous
  obtain ⟨d,pd,inj⟩ := section_inj per (fun t => i.sectionChart_analytic (t,0) trivial)
    (fun t => (i.sectionChart_det t).ne')
  let a := fun z : Plane × Plane => (z.2.1,z.1.1)
  let b := fun z : Plane × Plane => (z.2.2,z.1.2)
  have ca : Continuous a := by unfold a; fun_prop
  have cb : Continuous b := by unfold b; fun_prop
  let E := {z : Plane × Plane | C (a z) = C (b z) → ∃ n : ℤ, b z = a z + n • k}
  have n : ({0} : Set Plane) ×ˢ angularCell ⊆ interior E := by
    rintro ⟨u,x,y⟩ ⟨hu,_⟩
    change u = 0 at hu
    subst u
    rw [mem_interior_iff_mem_nhds]
    by_cases h : C (x,0) = C (y,0)
    · obtain ⟨n,hn⟩ := i.section_center h
      let A := fun z => a z + n • k
      have ha : ∀ᶠ z in 𝓝 ((0:Plane),x,y), A z ∈ ball (y,0) d :=
        (ca.add continuous_const).continuousAt.eventually
          (isOpen_ball.eventually_mem (by change (x,0) + n • k ∈ ball (y,0) d
                                          rw [← hn]; exact mem_ball_self pd))
      have hb : ∀ᶠ z in 𝓝 ((0:Plane),x,y), b z ∈ ball (y,0) d :=
        cb.continuousAt.preimage_mem_nhds (ball_mem_nhds (y,0) pd)
      filter_upwards [ha,hb] with z hz hz'
      exact fun eq => ⟨n,inj y hz' hz (eq.symm.trans ((per.zsmul n) (a z)).symm)⟩
    · have ne : ∀ᶠ z in 𝓝 ((0:Plane),x,y), C (a z) ≠ C (b z) :=
        (isOpen_ne_fun (c.comp ca) (c.comp cb)).eventually_mem h
      exact ne.mono fun _ hn e => (hn e).elim
  have cp : IsCompact angularCell := isCompact_Icc.prod isCompact_Icc
  obtain ⟨u,v,ou,_,hu,hv,inc⟩ := generalized_tube_lemma isCompact_singleton cp isOpen_interior n
  obtain ⟨r,pr,sub⟩ := Metric.mem_nhds_iff.mp (ou.mem_nhds (hu (mem_singleton _)))
  refine ⟨r,pr,?_⟩
  intro x hx y hy eq
  obtain ⟨m,hm,_⟩ := existsUnique_sub_zsmul_mem_Ico two_pi_pos x.1 0
  obtain ⟨n,hn,_⟩ := existsUnique_sub_zsmul_mem_Ico two_pi_pos y.1 0
  rw [zero_add] at hm hn
  have mxy : (x.2,y.2) ∈ u := sub (by
    simpa [mem_ball,Prod.dist_eq,Real.dist_eq,max_lt_iff,flatBand,band] using And.intro hx hy)
  have ang : ((x-m • k).1,(y-n • k).1) ∈ angularCell := by
    exact ⟨by simpa [k] using Ico_subset_Icc_self hm,by simpa [k] using Ico_subset_Icc_self hn⟩
  have H : ((x.2,y.2),(x-m • k).1,(y-n • k).1) ∈ E := interior_subset (inc ⟨mxy,hv ang⟩)
  simp only [E,mem_ofPred_eq,a,b,show ((x-m • k).1,x.2) = x-m • k by ext <;> simp [k],
    show ((y-n • k).1,y.2) = y-n • k by ext <;> simp [k]] at H
  obtain ⟨l,hl⟩ := H (by rw [per.sub_zsmul_eq,per.sub_zsmul_eq]; exact eq)
  refine ⟨l-m+n,?_⟩
  rw [add_smul,sub_smul]
  change y = x + (l • k - m • k + n • k)
  rw [sub_eq_iff_eq_add.mp hl]
  abel

end ClockFace
end PlasmaLean.Circular.Construction.Flow.Persist
