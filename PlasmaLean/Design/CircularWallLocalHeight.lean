/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularWallGraphEnergy
public import PlasmaLean.Design.CircularWallBulkShell
public import Mathlib.Analysis.Calculus.ImplicitContDiff

/-! # A local height for the image of an embedded interface -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist
open Set Fields Real Axis
open PolynomialField Vacuum Design.RationalStellarator Rotation
open Harmonic Control Forms Contract
open Filter Topology

open scoped ComplexConjugate

open MeasureTheory


namespace CurvedFace

private theorem tube_source (i : CurvedFace) (q : Plane) {D : Space → BoxPoint}
    (an : AnalyticAt ℝ D (i.toTestFace.map q))
    (left : ∀ᶠ p in 𝓝 ((0:ℝ),q), D (i.tube p) = p)
    (right : ∀ᶠ x in 𝓝 (i.toTestFace.map q), i.tube (D x) = x) :
    ∀ᶠ x in 𝓝 (i.toTestFace.map q), x ∈ range i.toTestFace.map ↔ (D x).1 = 0 := by
  have zero (p) : i.tube (0,p) = i.toTestFace.map p := by simp [tube,ray]
  have base : D (i.toTestFace.map q) = (0,q) := by rw [← zero]; exact left.self_of_nhds
  obtain ⟨d,pd,sep⟩ := i.separated
  have ev : ∀ᶠ x in 𝓝 (i.toTestFace.map q), |(D x).1| < d :=
    an.continuousAt.fst.abs.eventually (gt_mem_nhds (by simpa [base]))
  filter_upwards [ev,right] with x hx eq
  constructor
  · rintro ⟨p,hp⟩
    obtain ⟨v,hv,ve⟩ := i.tube_cell (D x).1 (D x).2
    obtain ⟨u,hu,ue⟩ := i.tube_cell 0 p
    apply (sep _ _ hx (by simpa) v hv u hu _).1
    rw [ve,ue,Prod.mk.eta,eq,zero,hp]
  · intro h
    exact ⟨(D x).2, by rw [← zero,← h,Prod.mk.eta,eq]⟩

theorem local_height (i : CurvedFace) {Φ : ℝ → Space ≃ₜ Space} (h : SmoothPath Φ) (q : Plane) :
    ∃ f : Plane × ℝ → ℝ, ContDiffAt ℝ 1 f (q,0) ∧ f (q,0) = 0 ∧
      ∀ᶠ p : (Plane × ℝ) × ℝ in 𝓝 ((q,0),0),
        i.tube (p.2,p.1.1) ∈ Φ p.1.2 '' range i.toTestFace.map ↔ p.2 = f p.1 := by
  obtain ⟨D,an,left,right,_⟩ := i.tube_inverse q
  let u : (Plane × ℝ) × ℝ := ((q,0),0)
  let T := fun p : (Plane × ℝ) × ℝ => (Φ p.1.2).symm (i.tube (p.2,p.1.1))
  let F := fun p => (D (T p)).1
  have sym (x) : (Φ 0).symm x = x := (Φ 0).injective (by rw [Homeomorph.apply_symm_apply,h.start])
  have e : T u = i.toTestFace.map q := by simp [T,u,sym,tube,ray]
  have ct : ContDiffAt ℝ 1 T u := by
    have c : ContDiffAt ℝ 1 i.tube (0,q) := (i.tube_analytic i.normal_analytic _ trivial).contDiffAt
    exact (h.backward.of_le (by norm_num : (1 : WithTop ℕ∞) ≤ 2)).contDiffAt.comp u
      (f := fun p => (p.1.2,i.tube (p.2,p.1.1)))
      (contDiffAt_fst.snd.prodMk (c.comp u (contDiffAt_snd.prodMk contDiffAt_fst.fst)))
  have cf : ContDiffAt ℝ 1 F u :=
    ((show ContDiffAt ℝ 1 D (T u) by rw [e]; exact an.contDiffAt).comp u ct).fst
  have line : (fun r => F ((q,0),r)) =ᶠ[𝓝 (0:ℝ)] id := by
    have c : ContinuousAt (fun r : ℝ => (r,q)) 0 := by fun_prop
    filter_upwards [c.eventually left] with r hr
    simpa only [F,T,sym,id_eq] using congrArg Prod.fst hr
  have inv : ((fderiv ℝ F u).comp (ContinuousLinearMap.inr ℝ (Plane × ℝ) ℝ)).IsInvertible := by
    have L : HasFDerivAt (fun r : ℝ => ((q,(0:ℝ)),r))
        (ContinuousLinearMap.inr ℝ (Plane × ℝ) ℝ) 0 :=
      (hasFDerivAt_const _ _).prodMk (hasFDerivAt_id _)
    have law := (cf.differentiableAt one_ne_zero).hasFDerivAt.comp 0 L
    have eq := law.unique ((hasFDerivAt_id (𝕜 := ℝ) (0:ℝ)).congr_of_eventuallyEq line)
    rw [eq]
    exact ⟨ContinuousLinearEquiv.refl ℝ ℝ,rfl⟩
  refine ⟨cf.implicitFunction one_ne_zero inv,cf.contDiffAt_implicitFunction one_ne_zero inv,
    cf.implicitFunction_apply_self one_ne_zero inv,?_⟩
  have ev := i.tube_source q an left right
  rw [← e] at ev
  have z : F u = 0 := line.self_of_nhds
  filter_upwards [ct.continuousAt.eventually ev,
    cf.eventually_apply_eq_iff_implicitFunction one_ne_zero inv] with p hp he
  rw [z] at he
  rw [eq_comm,← he,show F p = 0 ↔ T p ∈ range i.toTestFace.map from hp.symm]
  exact (Φ p.1.2).toEquiv.image_eq_preimage_symm _ |>.symm ▸ Iff.rfl

end CurvedFace

end PlasmaLean.Circular.Construction.Flow.Persist
