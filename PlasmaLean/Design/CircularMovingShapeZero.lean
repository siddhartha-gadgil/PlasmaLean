/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingShapePressure

/-! # An unmoved outer face has zero exterior shape field -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.CoilControl.SmoothBoundary
open Set Filter Topology Fields MeasureTheory Real Forms Construction.Flow
open Construction.Flow.Persist Axis Construction.Flow.PhaseData Vacuum Fields.QSRank
open scoped RealInnerProductSpace


variable {i o : CurvedFace}

theorem ShapeTrace.zero_flux {B Y : Space → Space} (t : ShapeTrace i B 0 Y) :
    flux i Y = 0 := by
  obtain ⟨u,v,_,_,_,_,push,div⟩ := t
  have e (q) : u q • ((1,1) : AnglePoint) + v q • (0,1) = 0 := by
    apply i.emb.immersion q
    change fderiv ℝ i.toTestFace.map q _ = fderiv ℝ i.toTestFace.map q _
    rw [← push]
    simp
  have eu : u = 0 := funext fun q => by simpa using congrArg Prod.fst (e q)
  have ev : v = 0 := funext fun q => by simpa [eu] using congrArg Prod.snd (e q)
  rw [div,eu,ev]
  ext q
  simp [along]

theorem HarmonicSide.zero_neumann (a : HarmonicSide (core o.R o.z)ᶜ)
    (oo : o.Outward (core o.R o.z)) (axis : circle 0 ∈ core o.R o.z)
    (cp : IsCompact (closure (core o.R o.z))) (zero : SmoothBoundary.flux o a.Y = 0) :
    ∀ q, a.Y (o.toTestFace.map q) = 0 := by
  let E := (closure (core o.R o.z))ᶜ
  have op : IsOpen E := isClosed_closure.isOpen_compl
  have inc : E ⊆ (core o.R o.z)ᶜ := compl_subset_compl.mpr subset_closure
  have mo : MeasurableSet (core o.R o.z)ᶜ :=
    (o.emb.periodicTorus.isCompact_range_torusMap.isClosed.isOpen_compl.pathComponentIn
      (circle 0)).measurableSet.compl
  have vanish : ∀ x ∈ closure E, a.Y x = 0 := by
    apply gradient_zero op a.cy.continuous (fun x hx => a.grad x (inc hx))
    intro ε pe x hx
    have c := a.smooth ε
    have k := a.compact pe
    have ig := integrable_fieldDiv c k.isCompact (fun _ h => image_eq_zero_of_notMem_tsupport h)
    have z : SmoothBoundary.flux o (a.flux ε) = 0 := by
      funext q
      have h := congrFun zero q
      simp only [SmoothBoundary.flux,Pi.zero_apply] at h ⊢
      let y := o.toTestFace.map q
      change o.area q * ⟪trim ε (a.u y) • a.Y y,o.N q⟫ = 0
      rw [real_inner_smul_left,mul_left_comm,h,mul_zero]
    have eq := exterior_gauss o oo axis cp c k
    simp only [z,Pi.zero_apply,integral_zero] at eq
    have ae := (integral_eq_zero_iff_of_nonneg_ae
      ((ae_restrict_mem mo).mono (a.sign ε)) ig.integrableOn).mp eq
    have cf := continuous_fieldDiv c
    have same : EqOn (fieldDiv (a.flux ε)) (fun _ => 0) E :=
      Measure.eqOn_of_ae_eq (ae.filter_mono (ae_mono (Measure.restrict_mono inc le_rfl)))
        cf.continuousOn continuousOn_const (by rw [op.interior_eq]; exact subset_closure)
    rw [← a.cost ε x (inc hx)]
    exact same hx
  obtain ⟨r,pr,ray⟩ := oo
  intro q
  apply vanish
  have cont : Continuous (fun t : ℝ => o.tube (t,q)) :=
    (o.tube_analytic o.normal_analytic).continuous.comp (continuous_id.prodMk continuous_const)
  have lim : Tendsto (fun t : ℝ => o.tube (t,q)) (𝓝[>] 0) (𝓝 (o.toTestFace.map q)) := by
    simpa [CurvedFace.tube,CurvedFace.ray] using (cont.tendsto 0).mono_left
      (nhdsWithin_le_nhds (s := Ioi 0))
  apply mem_closure_of_tendsto lim
  filter_upwards [self_mem_nhdsWithin, (eventually_lt_nhds pr).filter_mono nhdsWithin_le_nhds]
    with t ht tr
  exact (ray t ⟨ht,tr⟩ q).2

theorem ShapeDerivative.exterior_zero {h : AnglePoint → ℝ} (a : ShapeDerivative i o h 0)
    (oo : o.Outward (core o.R o.z)) (axis : circle 0 ∈ core o.R o.z)
    (cp : IsCompact (closure (core o.R o.z))) :
    ∀ q, a.outside.Y (o.toTestFace.map q) = 0 :=
  a.outside.zero_neumann oo axis cp a.outerTrace.zero_flux

end PlasmaLean.Circular.CoilControl.SmoothBoundary
