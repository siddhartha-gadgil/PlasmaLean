/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphStackClassical

/-! # Local equilibrium from the two physical pressure equations -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow
open Set Filter Topology Fields MeasureTheory Real
open scoped Interval
open PolynomialField Vacuum Design.RationalStellarator Real Rotation
open Harmonic Axis Control Forms Contract CircleEquation
open PlasmaLean.Circular.CoilControl.Newton

namespace Persist.GraphMetric

open PhaseData Frequency CoilControl CoilControl.SmoothBoundary
open CurvedFace
open scoped RealInnerProductSpace
open AmbientShift
open scoped ContDiff

open Stress
open scoped Classical

variable {Ψ : Space ≃ₜ Space} {S U D : Set Space} {Y W : Space → Space}

theorem RegularMove.tangent_vector (h : RegularMove Ψ) (i : CurvedFace) (q : Plane)
    {w : Space} (t : ⟪w,movedNormal Ψ i q⟫ = 0) :
    ∃ v, fderiv ℝ (movedPoint Ψ i) q v = w := by
  rw [movedNormal,real_inner_smul_right] at t
  have eq := (mul_eq_zero.mp t).resolve_left
    (inv_ne_zero (norm_ne_zero_iff.mpr (h.conormal_ne i q)))
  rw [conormal,ContinuousLinearMap.adjoint_inner_right] at eq
  obtain ⟨v,e⟩ := SmoothBoundary.tangent_of_normal_zero i q eq
  refine ⟨v,?_⟩
  change fderiv ℝ (⇑Ψ ∘ i.toTestFace.map) q v = _
  rw [fderiv_comp q (h.smooth.differentiable (by norm_num) _)
    (show DifferentiableAt ℝ i.toTestFace.map q from (i.ak _ trivial).differentiableAt),
    ContinuousLinearMap.comp_apply,e,(h.invert _).self_apply_inverse]

theorem PhysicalRegion.side (r : PhysicalRegion U S Y W) {O : Set Space}
    (op : IsOpen O) (sub : D ⊆ interior U ∩ interior S) : SideVacuum O D W :=
  ⟨op,(r.regular.of_le (by norm_num)).contDiffOn,
    fun x m => r.vacuum.div_eq_zero x (sub m),fun x m => r.vacuum.curl_eq_zero x (sub m)⟩

variable {R z T w : ℝ → ℝ → ℝ} {P Q H : Space → Space}

structure LocalVacuum (R z T w : ℝ → ℝ → ℝ) (S : Set Space)
    (P Q H : Space → Space) : Prop where
  dom : StackDomains R z T w univ univ (interior S)
  vf : SideVacuum univ (core R z) P
  vg : SideVacuum univ (core T w \ closure (core R z)) Q
  vh : SideVacuum (interior S) (interior S \ closure (core T w)) H
  ti : ∀ y, ∃ v, fderiv ℝ (Forms.torusMap R z) y v = P (Forms.torusMap R z y)
  tj : ∀ y, ∃ v, fderiv ℝ (Forms.torusMap R z) y v = Q (Forms.torusMap R z y)
  tk : ∀ y, ∃ v, fderiv ℝ (Forms.torusMap T w) y v = Q (Forms.torusMap T w y)
  tl : ∀ y, ∃ v, fderiv ℝ (Forms.torusMap T w) y v = H (Forms.torusMap T w y)
  covers : closure (core T w) ⊆ interior S

theorem LocalVacuum.balance (a : LocalVacuum R z T w S P Q H)
    {μ p q r : ℝ} (pm : 0 < μ)
    (ji : ∀ y, ‖Q (Forms.torusMap R z y)‖^2 = ‖P (Forms.torusMap R z y)‖^2 + 2*μ*(p-q))
    (jo : ∀ y, ‖H (Forms.torusMap T w y)‖^2 = ‖Q (Forms.torusMap T w y)‖^2 + 2*μ*(q-r)) :
    Equilibrium (interior S) μ
      ((core R z).piecewise (fun _ => p) ((core T w).piecewise (fun _ => q) (fun _ => r)))
      ((core R z).piecewise P ((core T w).piecewise Q H)) := by
  have e := stack_balance_side a.dom a.vf a.vg a.vh a.ti a.tj a.tk a.tl pm ji jo
  rwa [union_eq_self_of_subset_left (subset_closure.trans a.covers)] at e

theorem RegularMove.local_vacuum (h : RegularMove Ψ) (i o : CurvedFace)
    {V K : Set Space} (dom : StackDomains R z T w U V K)
    (oo : o.Outward (core o.R o.z))
    (fi : movedPoint Ψ i = Forms.torusMap R z) (fo : movedPoint Ψ o = Forms.torusMap T w)
    (ei : Ψ '' core i.R i.z = core R z) (eo : Ψ '' core o.R o.z = core T w)
    (inc : closure (Ψ '' core o.R o.z) ⊆ interior S)
    {A B C : Space → Space}
    (p : PhysicalRegion (Ψ '' core i.R i.z) S A P)
    (q : PhysicalRegion (Ψ '' (core o.R o.z \ core i.R i.z)) S B Q)
    (r : PhysicalRegion (Ψ '' (core o.R o.z)ᶜ) S C H)
    (ti : ∀ y, ⟪P (movedPoint Ψ i y),movedNormal Ψ i y⟫ = 0)
    (tj : ∀ y, ⟪Q (movedPoint Ψ i y),movedNormal Ψ i y⟫ = 0)
    (tk : ∀ y, ⟪Q (movedPoint Ψ o y),movedNormal Ψ o y⟫ = 0)
    (tl : ∀ y, ⟪H (movedPoint Ψ o y),movedNormal Ψ o y⟫ = 0) :
    LocalVacuum R z T w S P Q H := by
  have outside : range (Forms.torusMap T w) ⊆ interior S := by
    rw [← fo]
    rintro _ ⟨y,rfl⟩
    apply inc
    rw [← Ψ.image_closure,o.closure_core_eq oo]
    exact mem_image_of_mem Ψ (.inr (mem_range_self y))
  rw [eo] at inc
  have m := subset_closure.trans inc
  refine ⟨⟨dom.inner,dom.outer,dom.oi,dom.oo,dom.ci,dom.co,dom.nested,subset_univ _,
    subset_univ _,subset_inter (subset_univ _) (subset_univ _),
    subset_inter (subset_univ _) outside⟩,p.side isOpen_univ ?_,q.side isOpen_univ ?_,
    r.side isOpen_interior ?_,?_,?_,?_,?_,inc⟩
  · rw [ei,dom.oi.interior_eq]
    exact subset_inter Subset.rfl (dom.nested.trans m)
  · rw [image_sdiff Ψ.injective,eo,ei,sdiff_eq,sdiff_eq,interior_inter,interior_compl,dom.oo.interior_eq]
    exact subset_inter Subset.rfl (inter_subset_left.trans m)
  · rw [image_compl_eq Ψ.bijective,eo,interior_compl]
    exact fun _ a => ⟨a.2,a.1⟩
  · rw [← fi]
    exact fun y => h.tangent_vector i y (ti y)
  · rw [← fi]
    exact fun y => h.tangent_vector i y (tj y)
  · rw [← fo]
    exact fun y => h.tangent_vector o y (tk y)
  · rw [← fo]
    exact fun y => h.tangent_vector o y (tl y)

/-- The exterior identification is only needed on the outer trace. -/
theorem LocalVacuum.toTrace {K : Set Space} {n : ℕ} [CompactSpace ↥K]
    (a : LocalVacuum R z T w S P Q H) (sk : S ⊆ interior K)
    (nest : closure (core R z) ⊆ core T w)
    {l : ℝ} (pl : 0 < l) (j : Jet K n)
    (g : HarmonicSide (core T w)ᶜ) (m : MemLp g.Y 2 (volume.restrict (core T w)ᶜ))
    (matchH : ∀ q, ∀ h : Forms.torusMap T w q ∈ K,
      jetValue j ⟨Forms.torusMap T w q,h⟩ + g.Y (Forms.torusMap T w q) = H (Forms.torusMap T w q)) :
    ∃ v : TraceVacuum l j (fun q => l⁻¹ • P (Forms.torusMap R z q))
        (fun q => l⁻¹ • Q (Forms.torusMap R z q)) (fun q => l⁻¹ • Q (Forms.torusMap T w q))
        (fun q => l⁻¹ • H (Forms.torusMap T w q)),
      v.R = R ∧ v.z = z ∧ v.S = T ∧ v.w = w := by
  have d : StackDomains R z T w univ univ K :=
    { a.dom with outside := fun _ h => ⟨mem_univ _,interior_subset (sk
        (interior_subset (a.dom.outside h).2))⟩ }
  have t (y : Space) : l • l⁻¹ • y = y := smul_inv_smul₀ pl.ne' _
  refine ⟨⟨R,z,T,w,univ,univ,P,Q,g,m,d,nest,a.covers.trans (interior_subset.trans sk),
    a.vf,a.vg,fun _ => (t _).symm,fun _ => (t _).symm,fun _ => (t _).symm,
    fun q => (matchH q _).trans (t _).symm,?_,?_,?_,?_⟩,rfl,rfl,rfl,rfl⟩
  · simpa only [t] using a.ti
  · simpa only [t] using a.tj
  · simpa only [t] using a.tk
  · simpa only [t] using a.tl

end Persist.GraphMetric
end PlasmaLean.Circular.Construction.Flow
