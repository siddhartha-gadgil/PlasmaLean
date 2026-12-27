/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphAdmissible

/-! # Linear space of admissible motions and its low Fourier traces -/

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

open Metric


open Frequency



open Stress Fields.CylAlgebra

open TraceProduct



open Fields.QSRank
variable {K : Set Space} {n : ℕ} {j : Jet K n} {A B D E : Map3} {l : ℝ}
variable {v : TraceVacuum l j A B D E} {H : Space → Space} {N M : Map3}
  {x y : MotionData}

private theorem trace_continuous (v : TraceVacuum l j A B D E) (hc : ContinuousOn H K)
    {u : Space → ℝ} (cu : ContDiff ℝ 2 u) :
    let T := Forms.torusMap v.S v.w
    Continuous (fun r => fderiv ℝ u (T r) (faceJac T r • (H+v.correction.Y) (T r))) := by
  intro T
  have ct : ContDiff ℝ 2 T := v.dom.outer.contDiff_torusMap
  have d := ct.continuous_fderiv (by norm_num)
  have a := d.clm_apply (continuous_const (y := ((1,0) : Plane)))
  have b := d.clm_apply (continuous_const (y := ((0,1) : Plane)))
  have cj : Continuous (faceJac T) :=
    (((a.inner a).mul (b.inner b)).sub ((a.inner b).pow 2)).sqrt
  have c : Continuous (H ∘ T) :=
    hc.comp_continuous ct.continuous fun r => (v.dom.outside (mem_range_self r)).2
  exact ((cu.continuous_fderiv (by norm_num)).comp ct.continuous).clm_apply
    (cj.smul (c.add (v.correction.cy.continuous.comp ct.continuous)))

private theorem cell_add {p q : Label} (cp : Continuous p) (cq : Continuous q) :
    SmoothBoundary.cell (fun z => p z + q z) = SmoothBoundary.cell p + SmoothBoundary.cell q := by
  erw [cell_eq (cp.add cq),cell_eq cp,cell_eq cq,
    integral_add (cell_integrable cp) (cell_integrable cq)]

private theorem test_inner_int {P : Set Space} {Z : Space → Space}
    (m : MemLp Z 2 (volume.restrict P)) {u : Space → ℝ} (cu : ContDiff ℝ 2 u)
    (ku : HasCompactSupport u) :
    Integrable (fun z => ⟪Z z,gradient u z⟫) (volume.restrict P) := by
  have g := test_gradient_mem P cu ku
  apply (L2.integrable_inner (𝕜 := ℝ) (m.toLp Z) (g.toLp (gradient u))).congr
  filter_upwards [m.coeFn_toLp,g.coeFn_toLp] with z hz he
  simp only [hz,he]

theorem Admissible.add (a : Admissible v H N M x) (b : Admissible v H N M y)
    (hc : ContinuousOn H K) : Admissible v H N M (x+y) := by
  refine ⟨a.ch.add b.ch,⟨?_,?_⟩,a.ck.add b.ck,⟨?_,?_⟩,a.cv.add b.cv,a.cw.add b.cw,
    ?_,?_,?_,a.ext.1.add b.ext.1,?_⟩
  · intro r s; simp [a.ph.first,b.ph.first]
  · intro r s; simp [a.ph.second,b.ph.second]
  · intro r s; simp [a.pk.first,b.pk.first]
  · intro r s; simp [a.pk.second,b.pk.second]
  · intro r; simp [inner_add_left,a.pi,b.pi]
  · intro r; simp [inner_add_left,a.pw,b.pw]
  · intro r; simp [inner_add_left,a.po,b.po]
  · intro u cu ku
    have c := trace_continuous v hc cu
    simp only [Prod.fst_add,Prod.snd_add,Pi.add_apply,inner_add_left,add_mul]
    erw [integral_add (test_inner_int a.ext.1 cu ku) (test_inner_int b.ext.1 cu ku),
      a.ext.2 u cu ku,b.ext.2 u cu ku,
      cell_add (a.ck.continuous.mul c) (b.ck.continuous.mul c)]
    rw [← neg_add]
    rfl

theorem Admissible.smul (a : Admissible v H N M x) (r : ℝ) :
    Admissible v H N M (r • x) := by
  refine ⟨contDiff_const.smul a.ch,⟨?_,?_⟩,contDiff_const.smul a.ck,⟨?_,?_⟩,
    contDiff_const.smul a.cv,contDiff_const.smul a.cw,?_,?_,?_,a.ext.1.const_smul r,?_⟩
  · intro u w; simp [a.ph.first]
  · intro u w; simp [a.ph.second]
  · intro u w; simp [a.pk.first]
  · intro u w; simp [a.pk.second]
  · intro u; simp [real_inner_smul_left,a.pi]
  · intro u; simp [real_inner_smul_left,a.pw]
  · intro u; simp [real_inner_smul_left,a.po]
  · intro u cu ku
    simp only [Prod.smul_fst,Prod.smul_snd,Pi.smul_apply,real_inner_smul_left,
      smul_eq_mul,mul_assoc]
    rw [integral_const_mul,a.ext.2 u cu ku]
    simp only [SmoothBoundary.cell,intervalIntegral.integral_const_mul,mul_neg]

theorem Admissible.zero (v : TraceVacuum l j A B D E) (H : Space → Space) (N M : Map3) :
    Admissible v H N M 0 := by
  refine ⟨contDiff_const,⟨fun _ _ => rfl, fun _ _ => rfl⟩,contDiff_const,
    ⟨fun _ _ => rfl,fun _ _ => rfl⟩,contDiff_const,contDiff_const,?_,?_,?_,MemLp.zero,?_⟩
  · simp
  · simp
  · simp
  · intro u cu ku
    simp [SmoothBoundary.cell]

variable (v : TraceVacuum l j A B D E) (H : Space → Space) (N M : Map3)

def motions (hc : ContinuousOn H K) : Submodule ℝ MotionData where
  carrier := {x | Admissible v H N M x}
  zero_mem' := Admissible.zero v H N M
  add_mem' := fun a b => Admissible.add a b hc
  smul_mem' := fun r _ a => Admissible.smul a r

def lowTrace (hc : ContinuousOn H K) (L : Finset FaceMode) :
    (motions v H N M hc) →ₗ[ℝ] ((↥L → ℂ) × (↥L → ℂ)) :=
  let h : (motions v H N M hc) →ₗ[ℝ] Label :=
    (LinearMap.fst ℝ _ _).comp (motions v H N M hc).subtype
  let k : (motions v H N M hc) →ₗ[ℝ] Label :=
    (LinearMap.fst ℝ _ _).comp ((LinearMap.snd ℝ _ _).comp (motions v H N M hc).subtype)
  (traceMap L h (fun x => (show Admissible v H N M x.val from x.property).ch.continuous)).prod
    (traceMap L k (fun x => (show Admissible v H N M x.val from x.property).ck.continuous))

end Persist.GraphMetric
end PlasmaLean.Circular.Construction.Flow
