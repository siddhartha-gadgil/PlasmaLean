/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingShapeSymmetryRows

/-! # From angular Neumann data to the weighted trace identity -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.CoilControl.SmoothBoundary
open Set Filter Topology Fields MeasureTheory Real Forms Construction.Flow
open Construction.Flow.Persist Axis Construction.Flow.PhaseData Vacuum
open scoped RealInnerProductSpace




def chartDiv (A : AnglePoint → AnglePoint) (q : AnglePoint) :=
  fderiv ℝ (fun p => (A p).1) q (1,0) + fderiv ℝ (fun p => (A p).2) q (0,1)

theorem ShapeTrace.of_chart {i : CurvedFace} {h : AnglePoint → ℝ} {B Y : Space → Space}
    {A : AnglePoint → AnglePoint} (ca : ContDiff ℝ 1 A)
    (pa : ∀ d, (∀ q, i.toTestFace.map (q+d) = i.toTestFace.map q) → ∀ q, A (q+d) = A q)
    (push : ∀ q, fderiv ℝ i.toTestFace.map q (A q) = B (i.toTestFace.map q))
    (ch : ContDiff ℝ 1 h) (ph : Periodic h)
    (data : flux i Y = chartDiv (fun q => (i.area q * h q) • A q)) :
    ShapeTrace i B h Y := by
  let M := fun q => (i.area q * h q) • A q
  let u := fun q => (M q).1
  let v := fun q => (M q).2
  have cm : ContDiff ℝ 1 M := (i.area_smooth.mul ch).smul ca
  have cu : ContDiff ℝ 1 u := cm.fst
  have cv : ContDiff ℝ 1 v := cm.snd
  have per (F : AnglePoint → ℝ) : Periodic (F ∘ M) := by
    have hper (d) (e : ∀ q, i.toTestFace.map (q+d) = i.toTestFace.map q)
        (q) (eq : h (q+d) = h q) : M (q+d) = M q := by
      simp only [M,CurvedFace.area,pa d e q,eq,jac_per e]
    constructor
    · intro x y
      exact congrArg F (by
        simpa using hper (2*π,0) i.emb.periodicTorus.torusMap_add_θ
          (x,y) (by simpa using ph.first x y))
    · intro x y
      exact congrArg F (by
        simpa using hper (0,2*π) i.emb.periodicTorus.torusMap_add_φ
          (x,y) (by simpa using ph.second x y))
  refine ⟨u,v-u,cu,per Prod.fst,cv.sub cu,per (fun q => q.2-q.1),?_,?_⟩
  · intro q
    have e : u q • ((1,1) : AnglePoint) + (v-u) q • (0,1) = M q := by
      ext <;> simp [u,v]
    rw [e,← push]
    exact (map_smul _ _ _).symm
  · rw [data]
    funext q
    change fderiv ℝ u q (1,0) + fderiv ℝ v q (0,1) =
      fderiv ℝ u q (1,1) + fderiv ℝ (v-u) q (0,1)
    rw [fderiv_sub (cv.differentiable one_ne_zero q) (cu.differentiable one_ne_zero q),
      show ((1,1):AnglePoint) = (1,0)+(0,1) by simp,map_add]
    simp

theorem ShapeTrace.inner_field (i : CurvedFace) {h : AnglePoint → ℝ} {D : Space → Space}
    (ch : ContDiff ℝ 1 h) (ph : Periodic h)
    (data : flux i D = chartDiv (fun q => (i.area q * h q) • i.U q)) :
    ShapeTrace i i.X h D := by
  apply ShapeTrace.of_chart i.frame.choose_spec.choose_spec.1.contDiff _ i.components.1 ch ph data
  intro d e q
  exact (i.frame.choose_spec.choose_spec.2.2.2.2.2.1 d e (fun x => congrArg i.X (e x))
    (fun x => congrArg i.Y (e x)) q).1

theorem ShapeTrace.outer_field (i : CurvedFace) {h : AnglePoint → ℝ} {D : Space → Space}
    (ch : ContDiff ℝ 1 h) (ph : Periodic h)
    (data : ∀ q, fderiv ℝ (i.fluxWeight*h) q (i.ω,1) = i.area q * ⟪D (i.toTestFace.map q),i.N q⟫) :
    ShapeTrace i i.Y h D := by
  let w := i.fluxWeight*h
  have cw : ContDiff ℝ 1 w := i.fluxWeight_smooth.mul ch
  have pw : Periodic w := by
    constructor
    · intros; simp [w,i.fluxWeight_a,ph.first]
    · intros; simp [w,i.fluxWeight_u,ph.second]
  let A := fun q => w q * i.ω
  have ca : ContDiff ℝ 1 A := cw.mul contDiff_const
  have pa : Periodic A :=
    ⟨fun x y => congrArg (· * i.ω) (pw.first x y),fun x y => congrArg (· * i.ω) (pw.second x y)⟩
  refine ⟨A,w-A,ca,pa,cw.sub ca,⟨?_,?_⟩,?_,?_⟩
  · intros; simp only [Pi.sub_apply,pw.first,pa.first]
  · intros; simp only [Pi.sub_apply,pw.second,pa.second]
  · intro q
    have e : A q • ((1,1) : AnglePoint) + (w-A) q • (0,1) = w q • (i.ω,1) := by
      ext <;> simp [A]
    rw [e,← i.vel q,map_smul,map_smul,smul_smul]
    simp only [w,CurvedFace.fluxWeight,Pi.mul_apply]
    ring_nf
  · funext q
    change i.area q * ⟪D (i.toTestFace.map q),i.N q⟫ =
      fderiv ℝ A q (1,1) + fderiv ℝ (w-A) q (0,1)
    rw [← data,fderiv_sub (cw.differentiable one_ne_zero q) (ca.differentiable one_ne_zero q)]
    change fderiv ℝ w q (i.ω,1) = _
    have da : fderiv ℝ A q = i.ω • fderiv ℝ w q := by
      change fderiv ℝ (w * fun _ => i.ω) q = _
      rw [fderiv_mul (cw.differentiable one_ne_zero q) (differentiableAt_const _)]
      simp
    rw [da,show ((i.ω,1):AnglePoint) = i.ω • ((1,1):AnglePoint) + (1-i.ω) • (0,1) by
      ext <;> simp,map_add,map_smul,map_smul]
    simp
    ring

/-- On a straightened trace, immersion determines the two current components.
Their sum is the weighted height, so no separate regularity of the height is needed. -/
theorem ShapeTrace.outer_flux {i : CurvedFace} {h : AnglePoint → ℝ} {D : Space → Space}
    (t : ShapeTrace i i.Y h D) :
    flux i D = along i.ω (i.fluxWeight*h) := by
  obtain ⟨u,v,cu,_,cv,_,push,div⟩ := t
  let w := i.fluxWeight*h
  have pair (q) : w q • (i.ω,1) = u q • ((1,1) : AnglePoint) + v q • (0,1) := by
    apply i.emb.immersion q
    change fderiv ℝ i.toTestFace.map q _ = fderiv ℝ i.toTestFace.map q _
    rw [← push,← i.vel q,map_smul,map_smul,smul_smul]
    simp only [w,CurvedFace.fluxWeight,Pi.mul_apply]
    ring_nf
  have hw : w = u+v := by
    funext q
    simpa using congrArg Prod.snd (pair q)
  have hu : u = w * fun _ => i.ω := by
    funext q
    simpa using (congrArg Prod.fst (pair q)).symm
  have cw : ContDiff ℝ 1 w := hw.symm ▸ cu.add cv
  have hv : v = w-u := by rw [hw,add_sub_cancel_left]
  rw [div,hv]
  funext q
  change fderiv ℝ u q (1,1) + fderiv ℝ (w-u) q (0,1) = fderiv ℝ w q (i.ω,1)
  have du : fderiv ℝ u q = i.ω • fderiv ℝ w q := by
    rw [hu,fderiv_mul (cw.differentiable one_ne_zero q) (differentiableAt_const _)]
    simp
  rw [fderiv_sub (cw.differentiable one_ne_zero q) (cu.differentiable one_ne_zero q),
    du,show ((i.ω,1):AnglePoint) = i.ω • ((1,1):AnglePoint) + (1-i.ω) • (0,1) by
      ext <;> simp,map_add,map_smul,map_smul]
  simp
  ring

end PlasmaLean.Circular.CoilControl.SmoothBoundary
