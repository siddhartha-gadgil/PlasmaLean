/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingNeumannPressure

/-! # Differentiation of the interior double layer -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.CoilControl
open Set Filter Topology Fields MeasureTheory Real
open Forms Construction.Flow



namespace SmoothBoundary

open Construction.Flow.Persist Axis Construction.Flow.PhaseData Fields.QSRank Vacuum
open scoped RealInnerProductSpace Classical

theorem double_deriv (i : CurvedFace) {w : AnglePoint → ℝ} (cw : Continuous w)
    {y : Space} (off : y ∉ range i.toTestFace.map) (v : Space) :
    HasDerivAt (fun t : ℝ =>
      cell (w * flux i (fun x => -inverseCube (x-(y+t • v)))))
      (cell (w * flux i (fun x => fderiv ℝ inverseCube (x-y) v))) 0 := by
  let l := fun t : ℝ => y + t • v
  have e : l 0 = y := by simp [l]
  have cl : Continuous l := by unfold l; fun_prop
  have near : ∀ᶠ t in 𝓝 (0:ℝ), ∀ q, i.toTestFace.map q ≠ l t := by
    have h : l 0 ∈ (range i.toTestFace.map)ᶜ := by rw [e]; exact off
    have ck : IsClosed (range i.toTestFace.map) :=
      i.emb.periodicTorus.isCompact_range_torusMap.isClosed
    filter_upwards [cl.continuousAt.eventually (ck.isOpen_compl.mem_nhds h)] with t ht
    exact fun q eq => ht ⟨q,eq⟩
  have ca : Continuous i.area := jac_cont i.toClockFace
  have fst := cell_deriv
    (f := fun t => w * flux i (fun x => -inverseCube (x-l t)))
    (g := fun t => w * flux i (fun x => fderiv ℝ inverseCube (x-l t) v))
  rw [e] at fst
  apply fst
  · filter_upwards [near] with t ht
    apply cw.mul
    exact ca.mul ((continuous_iff_continuousAt.mpr fun q =>
      ((inverseCube_contDiffOn.contDiffAt
        (isOpen_ne.mem_nhds (sub_ne_zero.mpr (ht q)))).continuousAt.comp
          (f := fun q => i.toTestFace.map q - l t)
          ((i.ak.continuous.continuousAt (x := q)).sub continuousAt_const)).neg).inner i.cn)
  · filter_upwards [near] with t ht
    intro q
    have dl : HasDerivAt l v t := by
      simpa only [one_smul] using! (((hasDerivAt_id' t).smul_const v).const_add y)
    have d := (inverseCube_contDiffOn.contDiffAt
      (isOpen_ne.mem_nhds (sub_ne_zero.mpr (ht q)))).differentiableAt (by simp)
    have h := (d.hasFDerivAt.comp_hasDerivAt t
      (dl.const_sub (i.toTestFace.map q))).neg.inner ℝ (hasDerivAt_const t (i.N q))
    simp only [map_neg,neg_neg,inner_zero_right,zero_add] at h
    exact (h.const_mul (i.area q)).const_mul (w q)
  · filter_upwards [near] with t ht
    intro q
    have dc := (inverseCube_contDiffOn.contDiffAt
      (isOpen_ne.mem_nhds (sub_ne_zero.mpr (ht q)))).continuousAt_fderiv (by simp)
    have ce := dc.comp (f := fun p : ℝ × AnglePoint => i.toTestFace.map p.2 - l p.1)
      (((i.ak.continuous.comp continuous_snd).sub
        (cl.comp continuous_fst)).continuousAt (x := (t,q)))
    exact (cw.comp continuous_snd).continuousAt.mul ((ca.comp continuous_snd).continuousAt.mul
      ((ce.clm_apply continuousAt_const).inner (i.cn.comp continuous_snd).continuousAt))

end SmoothBoundary

end PlasmaLean.Circular.CoilControl
