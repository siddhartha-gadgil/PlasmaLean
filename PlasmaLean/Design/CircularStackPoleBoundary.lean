/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularStackPole

/-! # Differentiation of the boundary representation in the source position -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.CoilControl
open Set Filter Topology Fields MeasureTheory Real
open Forms Construction.Flow



namespace SmoothBoundary

open Construction.Flow.Persist Axis Construction.Flow.PhaseData Fields.QSRank Vacuum
open scoped RealInnerProductSpace Classical

theorem moving_dipole_cont (i : CurvedFace) (μ : ℝ) (y u v : Space)
    (t : ℝ) (q : AnglePoint) (off : i.toTestFace.map q ≠ poleLine μ y u v t) :
    ContinuousAt (fun p : ℝ × AnglePoint =>
      dipole μ (poleLine μ y u v p.1) u v (i.toTestFace.map p.2)) (t,q) := by
  have c : Continuous (fun p : ℝ × AnglePoint =>
      i.toTestFace.map p.2 - poleLine μ y u v p.1) :=
    (i.ak.continuous.comp continuous_snd).sub
      ((show Continuous (poleLine μ y u v) from continuous_iff_continuousAt.mpr
        fun t => (pole_deriv μ y u v t).continuousAt).comp continuous_fst)
  have h := inverseCube_contDiffOn.contDiffAt (isOpen_ne.mem_nhds (sub_ne_zero.mpr off))
  have df := (h.continuousAt_fderiv (by simp)).comp (f := fun p : ℝ × AnglePoint => i.toTestFace.map p.2 - poleLine μ y u v p.1) (c.continuousAt (x := (t,q)))
  apply (continuousAt_const (y := -μ/4) |>.smul
    (df.clm_apply (continuousAt_const (y := cross u v)))).congr
  filter_upwards [(c.continuousAt (x := (t,q))).eventually_ne (sub_ne_zero.mpr off)] with p hp
  exact (dipole_value μ _ _ _ (sub_ne_zero.mp hp)).symm

theorem moving_scalar_cont (i : CurvedFace) (μ : ℝ) (y u v : Space)
    (t : ℝ) (q : AnglePoint) (off : i.toTestFace.map q ≠ poleLine μ y u v t) :
    ContinuousAt (fun p : ℝ × AnglePoint =>
      dipolePotential μ (poleLine μ y u v p.1) u v (i.toTestFace.map p.2)) (t,q) := by
  have c : Continuous (fun p : ℝ × AnglePoint =>
      i.toTestFace.map p.2 - poleLine μ y u v p.1) :=
    (i.ak.continuous.comp continuous_snd).sub
      ((show Continuous (poleLine μ y u v) from continuous_iff_continuousAt.mpr
        fun t => (pole_deriv μ y u v t).continuousAt).comp continuous_fst)
  have h := inverseCube_contDiffOn.contDiffAt (isOpen_ne.mem_nhds (sub_ne_zero.mpr off))
  exact continuousAt_const.mul
    ((h.continuousAt.comp (f := fun p : ℝ × AnglePoint => i.toTestFace.map p.2 - poleLine μ y u v p.1) (c.continuousAt (x := (t,q)))).inner continuousAt_const)

theorem boundary_deriv (i : CurvedFace) (a : HarmonicSide (core i.R i.z)ᶜ)
    (μ : ℝ) (y u v : Space) (off : y ∉ range i.toTestFace.map) :
    HasDerivAt (fun t =>
      cell ((a.u ∘ i.toTestFace.map) * flux i (fun x => -inverseCube (x-poleLine μ y u v t))) -
      cell (((fun x => 1 / ‖x-poleLine μ y u v t‖) ∘ i.toTestFace.map) * flux i a.Y))
      (cell ((a.u ∘ i.toTestFace.map) * flux i (dipole μ y u v)) -
        cell ((dipolePotential μ y u v ∘ i.toTestFace.map) * flux i a.Y)) 0 := by
  let l := poleLine μ y u v
  have e : l 0 = y := by simp [l,poleLine]
  have cl : Continuous l := continuous_iff_continuousAt.mpr
    fun t => (pole_deriv μ y u v t).continuousAt
  have near : ∀ᶠ t in 𝓝 (0:ℝ), ∀ q, i.toTestFace.map q ≠ l t := by
    have h : l 0 ∈ (range i.toTestFace.map)ᶜ := by rw [e]; exact off
    have ck : IsClosed (range i.toTestFace.map) :=
      i.emb.periodicTorus.isCompact_range_torusMap.isClosed
    filter_upwards [cl.continuousAt.eventually (ck.isOpen_compl.mem_nhds h)] with t ht
    exact fun q eq => ht ⟨q,eq⟩
  have cf := flux_cont i a.cy.continuous
  have ca : Continuous i.area := jac_cont i.toClockFace
  have cu := a.cu.continuous.comp i.ak.continuous
  have fst := cell_deriv
    (f := fun t => (a.u ∘ i.toTestFace.map) * flux i (fun x => -inverseCube (x-l t)))
    (g := fun t => (a.u ∘ i.toTestFace.map) * flux i (dipole μ (l t) u v))
  have snd := cell_deriv
    (f := fun t => ((fun x => 1 / ‖x-l t‖) ∘ i.toTestFace.map) * flux i a.Y)
    (g := fun t => (dipolePotential μ (l t) u v ∘ i.toTestFace.map) * flux i a.Y)
  rw [e] at fst snd
  apply HasDerivAt.sub
  · apply fst
    · filter_upwards [near] with t ht
      apply cu.mul
      exact ca.mul ((continuous_iff_continuousAt.mpr fun q =>
        ((inverseCube_contDiffOn.contDiffAt
          (isOpen_ne.mem_nhds (sub_ne_zero.mpr (ht q)))).continuousAt.comp
            (f := fun q => i.toTestFace.map q - l t)
            ((i.ak.continuous.continuousAt (x := q)).sub continuousAt_const)).neg).inner i.cn)
    · filter_upwards [near] with t ht
      intro q
      have h := (pole_vector μ y u v _ (ht q)).inner ℝ (hasDerivAt_const t (i.N q))
      simp only [inner_zero_right,zero_add] at h
      exact (h.const_mul (i.area q)).const_mul (a.u (i.toTestFace.map q))
    · filter_upwards [near] with t ht
      intro q
      exact (cu.comp continuous_snd).continuousAt.mul ((ca.comp continuous_snd).continuousAt.mul
        ((moving_dipole_cont i μ y u v t q (ht q)).inner (i.cn.comp continuous_snd).continuousAt))
  · apply snd
    · filter_upwards [near] with t ht
      have h : Continuous (fun q => 1 / ‖i.toTestFace.map q-l t‖) :=
        continuous_const.div (i.ak.continuous.sub continuous_const).norm
          (fun q => norm_ne_zero_iff.mpr (sub_ne_zero.mpr (ht q)))
      exact h.mul cf
    · filter_upwards [near] with t ht
      exact fun q => (pole_scalar μ y u v _ (ht q)).mul_const _
    · filter_upwards [near] with t ht
      exact fun q => (moving_scalar_cont i μ y u v t q (ht q)).mul
        (cf.comp continuous_snd).continuousAt

end SmoothBoundary

end PlasmaLean.Circular.CoilControl
