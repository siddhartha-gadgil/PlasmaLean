/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphJointControl
public import PlasmaLean.Design.CircularMovingSynthesisJoint

/-! # Persistence of circulation under moving graph perturbations -/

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

private theorem vector_joint {X : Type} [TopologicalSpace X] {A : X → VectorModes}
    {q : X → Plane} (ha : Continuous A) (hq : Continuous q) :
    Continuous (fun x => vectorEval (s := 18) (by norm_num) (q x) (A x)) := by
  apply (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 => ℝ)).symm.continuous.comp
    (f := fun x j => synthesis 18 (A x j) (q x))
  apply continuous_pi
  intro j
  exact (synthesis_joint (s := 18) (m := 0) (by norm_num)).continuous.comp
    (((continuous_apply j).comp ha).prodMk hq)

/-- Circulation of a spectral trace around a meridian of the displaced graph. -/
def tracePeriod (i : CurvedFace) (l : ℝ) (z : ScalarModes × VectorModes) (v : ℝ) :=
  ∫ a in (0:ℝ)..2*π, ⟪l • vectorEval (s := 18) (by norm_num) (a,v) z.2,
    fderiv ℝ (i.chart (synthesis 19 z.1)) (a,v) (1,0)⟫

theorem tracePeriod_continuous (i : CurvedFace) (pos : ∀ a b, 0 < i.R a b) (l : ℝ) :
    Continuous (Function.uncurry (tracePeriod i l)) := by
  obtain ⟨T,cT,ev⟩ := i.chart_tangent pos (1,0)
  unfold Function.uncurry tracePeriod
  simp_rw [← ev]
  apply intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
  unfold Function.uncurry
  exact ((continuous_const (y := l)).smul (vector_joint (continuous_snd.comp
    (continuous_fst.comp continuous_fst)) (continuous_snd.prodMk
      (continuous_snd.comp continuous_fst)))).inner
        (vector_joint (cT.continuous.comp (continuous_fst.comp
          (continuous_fst.comp continuous_fst))) (continuous_snd.prodMk
            (continuous_snd.comp continuous_fst)))

theorem tracePeriod_periodic (i : CurvedFace) (pos : ∀ a b, 0 < i.R a b) (l : ℝ)
    (z : ScalarModes × VectorModes) : Function.Periodic (tracePeriod i l z) (2*π) := by
  obtain ⟨T,_,ev⟩ := i.chart_tangent pos (1,0)
  intro v
  have per (x : VectorModes) (a : ℝ) :
      vectorEval (s := 18) (by norm_num) (a,v + 2*π) x =
      vectorEval (s := 18) (by norm_num) (a,v) x := by
    ext j
    exact (synthesis_periodic (s := 18) (x j)).second a v
  unfold tracePeriod
  simp_rw [← ev, per]


private theorem uniform_meridians {Z : Type} [TopologicalSpace Z] {z₀ : Z}
    {F : Z → ℝ → ℝ} (c : Continuous (Function.uncurry F))
    (p : ∀ z, Function.Periodic (F z) (2*π)) {μ τ : ℝ}
    (b : ∀ v, |F z₀ v / μ| ∈ Ioo 0 τ) :
    ∀ᶠ z in 𝓝 z₀, ∀ v, |F z v / μ| ∈ Ioo 0 τ := by
  let W := {x : Z × ℝ | |F x.1 x.2 / μ| ∈ Ioo 0 τ}
  have op : IsOpen W := isOpen_Ioo.preimage (c.div_const μ).abs
  have sub : {z₀} ×ˢ Icc 0 (2*π) ⊆ W := by
    rintro ⟨z,v⟩ ⟨hz,_⟩
    change z = z₀ at hz
    subst z
    exact b v
  obtain ⟨U,V,ou,_,su,sv,inW⟩ := generalized_tube_lemma isCompact_singleton isCompact_Icc op sub
  filter_upwards [ou.mem_nhds (su (mem_singleton _))] with z hz v
  obtain ⟨m,hm,_⟩ := existsUnique_sub_zsmul_mem_Ico two_pi_pos v 0
  rw [← (p z).sub_zsmul_eq m (x := v)]
  rw [zero_add] at hm
  exact inW (show (z, v - m • (2*π)) ∈ U ×ˢ V from ⟨hz,sv (Ico_subset_Icc_self hm)⟩)

/-- The strict current margin persists simultaneously on every meridian. -/
theorem tracePeriod_near (i : CurvedFace) (pos : ∀ a b, 0 < i.R a b)
    {l μ τ : ℝ} {A : VectorModes}
    (base : ∀ q, vectorEval (s := 18) (by norm_num) q A = i.Y (i.toTestFace.map q))
    (bound : ∀ v, |Stress.meridional i.toTestFace.map (l • i.Y) v / μ| ∈ Ioo 0 τ) :
    ∀ᶠ z in 𝓝 ((0, A) : ScalarModes × VectorModes), ∀ v,
      |tracePeriod i l z v / μ| ∈ Ioo 0 τ := by
  apply uniform_meridians (tracePeriod_continuous i pos l) (tracePeriod_periodic i pos l)
  intro v
  unfold tracePeriod
  simp_rw [i.chart_zero (s := 19) (by norm_num), base]
  exact bound v

/-- Only the shell trace is needed to transfer the current bound to the physical field. -/
theorem current_persistence (i : CurvedFace) (pos : ∀ a b, 0 < i.R a b)
    {l μ τ : ℝ} {X : Type} [TopologicalSpace X] {x₀ : X}
    {H : X → ScalarModes} {B : X → VectorModes} (ch : ContinuousAt H x₀)
    (cb : ContinuousAt B x₀) (h0 : H x₀ = 0)
    (base : ∀ q, vectorEval (s := 18) (by norm_num) q (B x₀) = i.Y (i.toTestFace.map q))
    (bound : ∀ v, |Stress.meridional i.toTestFace.map (l • i.Y) v / μ| ∈ Ioo 0 τ) :
    ∀ᶠ x in 𝓝 x₀, ∀ (K : Map3) (G : Space → Space),
      K = i.chart (synthesis 19 (H x)) →
      (∀ q, G (K q) = l • vectorEval (s := 18) (by norm_num) q (B x)) →
      ∀ v, |Stress.meridional K G v / μ| ∈ Ioo 0 τ := by
  have tend : Tendsto (fun x => (H x, B x)) (𝓝 x₀) (𝓝 (0,B x₀)) := by
    rw [← h0]
    exact ch.prodMk_nhds cb
  filter_upwards [tend.eventually (tracePeriod_near i pos base bound)] with x hx K G e tr v
  unfold Stress.meridional
  simp_rw [tr, e]
  exact hx v

end Persist.GraphMetric
end PlasmaLean.Circular.Construction.Flow
