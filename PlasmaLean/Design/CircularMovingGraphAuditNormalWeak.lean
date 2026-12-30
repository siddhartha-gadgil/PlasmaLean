/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphAuditNormalResponses

/-! # No flux and transported circulation on both normally displaced sheets -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
open Set Filter Topology Fields MeasureTheory Real
open scoped Interval
open PolynomialField Vacuum Design.RationalStellarator Real Rotation
open Harmonic Axis Control Forms Contract CircleEquation
open PlasmaLean.Circular.CoilControl.Newton

open PhaseData Frequency CoilControl CoilControl.SmoothBoundary
open CurvedFace
open scoped RealInnerProductSpace
open AmbientShift
open scoped ContDiff

open Metric

namespace TraceAudit

variable {i o : CurvedFace} {U V K L : Set Space} {F G H : Space → Space}
    {D : SurfacePair →ₗ[ℝ] (Space → Space)}

theorem Base.weak (base : Base i o U V K F G H) (lift : Deformation i o K L D) :
    ∀ᶠ x in 𝓝 (0 : SurfacePair), ∀ (Ψ : Space ≃ₜ Space), (∀ y, Ψ y = y + D x y) → ∀ u v w,
      WeakCorrection D (core i.R i.z) F x u →
      WeakCorrection D (core o.R o.z \ core i.R i.z) G x v →
      WeakCorrection D (core o.R o.z)ᶜ H x w → WeakStack Ψ i o K F G H u v w := by
  have ev := base.current lift
  obtain ⟨dom,oi,oo,nest,inside,cf,cg,ch,vf,vg,vh,fi,gi,go,ho⟩ := base
  obtain ⟨cp,sub,c,fix,shift,tr₁,tr₂⟩ := lift
  obtain ⟨rf,rg,rh⟩ := stack_no_flux i o dom oi oo nest cf.regular.localRegular cg.regular.localRegular
    ch.regular.localRegular vf vg vh fi gi go ho
  obtain ⟨M,_,em⟩ := graph_metric D cp (c.of_le (by norm_num)) fix
  filter_upwards [ev,em,graph_orientation D cp (c.of_le (by norm_num)) fix] with x ex mx ox
  intro Ψ e u v w hu hv hw
  have eq : ⇑Ψ = fun y => y + D x y := funext e
  have reg : ContDiff ℝ 3 Ψ := by
    rw [eq]
    exact contDiff_id.add ((c.of_le (by norm_num : (3 : WithTop ℕ∞) ≤ 15)).comp
      (contDiff_const.prodMk contDiff_id))
  have inv : ∀ y, (fderiv ℝ Ψ y).IsInvertible := by
    rw [eq]
    exact fun y => (ox y).1
  have p := reg.of_le (by norm_num : (2 : WithTop ℕ∞) ≤ 3)
  have fx (y) (hy : y ∉ interior K) := fix x y (fun m => hy (sub m))
  have ss : closure (core o.R o.z \ core i.R i.z) ⊆ closure (core o.R o.z) \ core i.R i.z :=
    closure_minimal (fun _ h => ⟨subset_closure h.1,h.2⟩) (isClosed_closure.sdiff dom.oi)
  have pos : ∀ y, 0 < (fderiv ℝ Ψ y).det := by
    rw [eq]
    exact fun y => (ox y).2
  obtain ⟨J₁,J₂,J₃,J₄,h⟩ := (ex u v w hu hv hw).transport
    dom.oi.measurableSet dom.oo.measurableSet reg inv pos
  refine ⟨rf.transport D cf.regular.localRegular Subset.rfl dom.oi.measurableSet e p inv mx fx hu,
    rg.transport D cg.regular.localRegular ss (dom.oo.measurableSet.diff dom.oi.measurableSet) e p inv mx fx hv,
    rh.transport D ch.regular.localRegular (closure_minimal Subset.rfl dom.oo.isClosed_compl)
      dom.oo.measurableSet.compl e p inv mx fx hw,J₁,J₂,J₃,J₄,?_⟩

  intro A ca ka sa
  have sp : tsupport (covector Ψ A) ⊆ interior K := by
    have h' : tsupport (covector Ψ A) ⊆ Ψ ⁻¹' tsupport A := by
      apply closure_minimal _ ((isClosed_tsupport _).preimage Ψ.continuous)
      intro y hy
      apply subset_tsupport
      exact fun he => hy (by simp [covector,show A (Ψ y) = 0 from he])
    intro y hy
    by_contra m
    have l : Ψ y ∈ interior K := sa (h' hy)
    rw [e,fx y m,add_zero] at l
    exact m l
  have cs := covector_smooth (n := 2) reg ca
  have ks := covector_compact Ψ ka
  obtain ⟨f₁,f₂,f₃⟩ := stack_reference_curl i o dom oi oo nest cf.regular.localRegular cg.regular.localRegular
    ch.regular.localRegular vf vg vh cs ks sp
  obtain ⟨g₁,g₂,g₃⟩ := h A ca ka
  have tr {E : Set Space} (me : MeasurableSet E) :=
    curl_transport p inv pos me (ca.of_le (by norm_num))
  have mi := dom.oi.measurableSet
  have mg := dom.oo.measurableSet.diff mi
  have mo := dom.oo.measurableSet.compl
  rw [tr mi] at g₁
  rw [tr mg] at g₂
  rw [tr mo] at g₃
  rw [tr mi,tr mg,tr mo,cf.regular.localRegular.curl_sum isClosed_closure subset_closure mi cs ks sp,
    cg.regular.localRegular.curl_sum (isClosed_closure.sdiff dom.oi)
      (U := core o.R o.z \ core i.R i.z) (fun _ h => ⟨subset_closure h.1,h.2⟩) mg cs ks sp,
    ch.regular.localRegular.curl_sum dom.oo.isClosed_compl Subset.rfl mo cs ks sp,
    f₁,f₂,f₃,g₁,g₂,g₃]
  unfold fullPair
  exact ⟨by ring,by ring,rfl⟩



end TraceAudit

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
