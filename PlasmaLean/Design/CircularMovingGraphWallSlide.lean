/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphWallFamily
public import PlasmaLean.Design.CircularMovingGraphWallWeightCurl
public import PlasmaLean.Design.CircularMovingGraphWallSlipLimit
public import PlasmaLean.Design.CircularMovingGraphEnergyLawFrozen

/-! # Conserving inner slides on the realized plasma -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow
open Set Filter Topology Fields MeasureTheory Real
open scoped Interval
open PolynomialField Vacuum Design.RationalStellarator Real Rotation
open Harmonic Axis Control Forms Contract CircleEquation
open PlasmaLean.Circular.CoilControl.Newton

namespace Persist.GraphMetric
open PhaseData Frequency CoilControl CoilControl.SmoothBoundary CurvedFace
open scoped RealInnerProductSpace ContDiff
open Fields.QSRank
namespace WallPath

variable {i o : CurvedFace} {Ψ : Space ≃ₜ Space}
    {U V D K W : Set Space} {l μ p q b C : ℝ} {j : Jet K 0}
    {A B G F : Map3} {H : Space → Space}
    {v : TraceVacuum l j A B G F}
    (u : WallData v H μ p q b i o U V D W Ψ C)

variable {X R Z : Space → Space}

/-- An inner slide allows arbitrary tangential motion at the interface. -/
def Slide (i : CurvedFace) (Ψ : Space ≃ₜ Space) (Z : Space → Space) : Prop :=
  ∀ q, ⟪Z (movedPoint Ψ i q),movedNormal Ψ i q⟫ = 0

theorem slide_sub {f : Label}
    (a : ∀ q, ⟪X (movedPoint Ψ i q),movedNormal Ψ i q⟫ = f q)
    (d : ∀ q, ⟪R (movedPoint Ψ i q),movedNormal Ψ i q⟫ = f q) :
    Slide i Ψ (X-R) := by
  intro z
  rw [Pi.sub_apply,inner_sub_left,a,d,sub_self]

include u in
theorem slide_div (c : ContDiff ℝ 1 Z) (s : Slide i Ψ Z) :
    (∫ x in core v.R v.z, fieldDiv Z x) = 0 := by
  rw [← u.inner,u.reg.gauss i u.ref.oi u.axis u.ref.dom.ci c,neg_eq_zero,movedFlux]
  simp_rw [u.reg.flux_eq i Z,s _,mul_zero,integral_zero]

include u in
theorem slide_closed (c : ContDiff ℝ 1 Z) (s : Slide i Ψ Z)
    {L : Space → Space} (h : ClosedTest (closure (core v.R v.z)) L) :
    (∫ x in core v.R v.z, ⟪frozen Z v.F x,L x⟫) = 0 := by
  have t (z) : ⟪v.F (movedPoint Ψ i z),movedNormal Ψ i z⟫ = 0 := by
    rw [u.first,v.trace₁]
    exact u.reg.tangent_perp i (K := torusMap v.R v.z) (congrFun u.first) z (v.tangent₁ z)
  have pair := u.reg.closed_core_local i u.ref.oi u.axis u.ref.dom.ci c v.coreVac.isOpen
    (by rw [u.inner]; exact v.dom.first) v.coreVac.contDiffOn t (g := 0) s (A := L)
    (by rwa [u.inner])
  rw [u.inner] at pair
  rw [pair]
  simp [wallPair]

include u in
theorem slide_gradient (c : ContDiff ℝ 1 Z) (s : Slide i Ψ Z)
    {Ω : Set Space} (op : IsOpen Ω) (sub : closure (core v.R v.z) ⊆ Ω)
    {f : Space → ℝ} (cf : ContDiffOn ℝ 1 f Ω) :
    (∫ x in core v.R v.z, ⟪frozen Z v.F x,gradient f x⟫) = 0 := by
  have m := frozen_local_mem v.dom.ci v.coreVac.isOpen v.dom.first c v.coreVac.contDiffOn
  have a : WallVacuum.Invisible (core v.R v.z) (m.toLp _) := by
    intro L h
    refine Eq.trans (integral_congr_ae ?_) (slide_closed u c s h)
    filter_upwards [m.coeFn_toLp] with x e
    rw [e]
  have g : ContinuousOn (gradient f) (closure (core v.R v.z)) :=
    (InnerProductSpace.toDual ℝ Space).symm.continuous.comp_continuousOn
      ((cf.continuousOn_fderiv_of_isOpen op le_rfl).mono sub)
  have n := (shell_mem v.dom.ci g).mono_measure (Measure.restrict_mono subset_closure le_rfl)
  have vis := WallVacuum.gradient_visible v.dom.ci v.dom.oi.measurableSet op sub cf n.coeFn_toLp
  have z := Submodule.inner_left_of_mem_orthogonal
    ((WallVacuum.mem_iff v.dom.ci _).mpr a) vis
  rw [L2.inner_def] at z
  refine Eq.trans (integral_congr_ae ?_) z
  filter_upwards [m.coeFn_toLp,n.coeFn_toLp] with x e h
  rw [e,h,real_inner_comm]


include u in
/-- Curl-freeness is used only on the open plasma region. The C¹ extension
permits the divergence theorem without assuming a vacuum continuation. -/
theorem slide_magnetic (c : ContDiff ℝ 1 Z) (s : Slide i Ψ Z) :
    (∫ x in core v.R v.z, ⟪v.F x,frozen Z v.F x⟫) = 0 := by
  obtain ⟨L,cl,_,e⟩ := cut_regular v.dom.ci v.coreVac.isOpen v.dom.first
    (by norm_num) v.coreVac.contDiffOn
  let R := fun y => cross (Z y) (L y)
  have cr : ContDiff ℝ 1 R := (crossBilinear.contDiff.comp c).clm_apply cl
  let S := fun y => cross (R y) (L y)
  have cs : ContDiff ℝ 1 S := (crossBilinear.contDiff.comp cr).clm_apply cl
  have w : (∫ x in core v.R v.z, ⟪v.F x,frozen Z v.F x⟫) =
      (∫ x in core v.R v.z, fieldDiv S x) := by
    apply setIntegral_congr_fun v.dom.oi.measurableSet
    intro x hx
    have eq := e x (subset_closure hx)
    have zero : fieldCurl L x = 0 := by
      rw [fieldCurl,eq.fderiv_eq]
      exact v.coreVac.curl_eq_zero x hx
    rw [show fieldDiv S x = _ from curl_div_pair cr cl x,
      zero,inner_zero_left,sub_zero,eq.self_of_nhds,real_inner_comm]
    exact congrArg (fun z => ⟪v.F x,z⟫) (frozen_congr e Z (subset_closure hx)).symm
  have t (z) : ⟪L (movedPoint Ψ i z),movedNormal Ψ i z⟫ = 0 := by
    have m : movedPoint Ψ i z ∈ closure (core v.R v.z) := by
      rw [← u.inner,← Ψ.image_closure,i.closure_core_eq u.ref.oi]
      exact mem_image_of_mem _ (Or.inr (mem_range_self z))
    rw [(e _ m).self_of_nhds,u.first,v.trace₁]
    exact u.reg.tangent_perp i (K := torusMap v.R v.z) (congrFun u.first) z (v.tangent₁ z)
  have triple (a b n : Space) :
      ⟪cross (cross a b) b,n⟫ = ⟪b,n⟫ * ⟪b,a⟫ - ⟪a,n⟫ * ⟪b,b⟫ := by
    rw [PiLp.inner_apply b b]
    simp [cross,crossProduct,PiLp.inner_apply,Fin.sum_univ_three]
    ring
  rw [w,← u.inner,u.reg.gauss i u.ref.oi u.axis u.ref.dom.ci cs,neg_eq_zero,movedFlux]
  simp_rw [u.reg.flux_eq i S]
  unfold Slide at s
  simp [S,R,triple,t,s]

theorem slide_div_sub (cx : ContDiff ℝ 1 X) (cr : ContDiff ℝ 1 R) (x : Space) :
    fieldDiv (X-R) x = fieldDiv X x - fieldDiv R x := by
  simp [fieldDiv,divOp,fderiv_sub (cx.differentiable one_ne_zero x)
    (cr.differentiable one_ne_zero x),Finset.sum_sub_distrib]

theorem slide_frozen_sub (v : TraceVacuum l j A B G F) (cx : ContDiff ℝ 1 X)
    (cr : ContDiff ℝ 1 R) {x : Space} (hx : x ∈ closure (core v.R v.z)) :
    frozen (X-R) v.F x = frozen X v.F x - frozen R v.F x := by
  obtain ⟨L,cl,_,_,e⟩ := frozen_extension v.dom.ci v.coreVac.isOpen v.dom.first
    (by norm_num) v.coreVac.contDiffOn
  rw [← e _ hx,← e X hx,← e R hx]
  have a := frozen_add (V := X-R) (cx.sub cr) cr cl
  rw [sub_add_cancel] at a
  exact eq_sub_iff_add_eq.mpr (congrFun a.symm x)

theorem slide_cont (v : TraceVacuum l j A B G F) (c : ContDiff ℝ 1 Z) :
    ContinuousOn (frozen Z v.F) (closure (core v.R v.z)) ∧
    ContinuousOn (fun x => -fieldDiv Z x) (closure (core v.R v.z)) :=
  ⟨slip_frozen_cont c v.coreVac.isOpen v.dom.first v.coreVac.contDiffOn,
    (continuous_fieldDiv c).neg.continuousOn⟩


include u in
theorem slide_contraction (c : ContDiff ℝ 1 Z) (s : Slide i Ψ Z)
    (cr : ContDiff ℝ 1 R) :
    (∫ x in core v.R v.z, ⟪frozen Z v.F x,gradient (fun y => ⟪v.F y,R y⟫) x⟫) = 0 :=
  slide_gradient u c s v.coreVac.isOpen v.dom.first (v.coreVac.contDiffOn.inner ℝ cr.contDiffOn)

include u in
theorem slide_mass (c : ContDiff ℝ 1 Z) (s : Slide i Ψ Z) :
    (∫ x in core v.R v.z, -fieldDiv Z x) = 0 := by
  rw [integral_neg,slide_div u c s,neg_zero]

end WallPath
end Persist.GraphMetric
end PlasmaLean.Circular.Construction.Flow
