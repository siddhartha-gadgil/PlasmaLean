/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularUniformCauchyVacuum


/-! # Uniform local extension of compatible data on a fixed graph -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Cauchy

open Filter Topology Fields

open Metric Set PolynomialField Vacuum Design.RationalStellarator
open Harmonic Axis Control

variable {ι : Type*}

open Vacuum
open scoped InnerProductSpace

theorem uniform_graph {h : Plane → ℝ} {F : ι → Plane → ℝ} {X : ι → Plane → Space} {x : Plane}
    (ah : AnalyticAt ℝ h x) (hf : UniformData X x)
    (compat : ∀ᶠ y in 𝓝 x, ∀ i, AnalyticAt ℝ (F i) y ∧ AnalyticAt ℝ (X i) y ∧
      ∀ v, ⟪X i y, fderiv ℝ (face h) y v⟫_ℝ = fderiv ℝ (F i) y v) :
    ∃ (Ω : Set Space) (B : ι → Space → Space) (D : ℝ), IsOpen Ω ∧ face h x ∈ Ω ∧
      (∀ i, VacuumField Ω (B i)) ∧ (∀ p ∈ Ω, ∀ i, ‖B i p‖ ≤ D ∧ ‖fderiv ℝ (B i) p‖ ≤ D) ∧
      ∀ᶠ y in 𝓝 x, ∀ i, B i (face h y) = X i y := by
  have a (v : Plane) : AnalyticAt ℝ (fun y => fderiv ℝ h y v) x :=
    ((ContinuousLinearMap.apply ℝ ℝ v).analyticAt _).comp ah.fderiv
  have am (i) : AnalyticAt ℝ (matrix h i) x := matrices_analytic (a _) (a _) i
  obtain ⟨Y,D,init,ev⟩ := uniform_evolution (am 0) (am 1) hf
  let B := fun i => Y i ∘ flatten h
  have val : ∀ᶠ y in 𝓝 x, ∀ i, B i (face h y) = X i y := by
    simpa [B,flatten_face] using init
  have cf : Tendsto (flatten h) (𝓝 (face h x)) (𝓝 (x,0)) := by
    rw [← flatten_face h x]
    exact (flatten_diff (p := face h x) ah.differentiableAt).continuousAt
  have ch : Tendsto horizontal (𝓝 (face h x)) (𝓝 x) := horizontal.continuous.tendsto _
  have sm : ∀ᶠ p in 𝓝 (face h x), ∀ i, ContDiffAt ℝ 2 (B i) p ∧
      fieldDiv (B i) p = 0 ∧ transverse (B i) p := by
    filter_upwards [cf.eventually ev,ch.eventually ah.eventually_analyticAt] with p s d i
    have eq := equations d.differentiableAt ((s i).1.differentiableAt (by norm_num)) (s i).2.1
    exact ⟨(s i).1.comp p (flatten_smooth d.contDiffAt),eq.1,eq.2.1⟩
  suffices zero : ∀ᶠ y in 𝓝 x, ∀ i, curlZ (B i) (face h y) = 0 by
    obtain ⟨Ω,op,m,v⟩ := uniform_vacuum ah.continuousAt sm zero
    let L := ‖fderiv ℝ (flatten h) (face h x)‖ + 1
    have cont : ContinuousAt (fun p => ‖fderiv ℝ (flatten h) p‖) (face h x) :=
      ((flatten_smooth (p := face h x) ah.contDiffAt).continuousAt_fderiv (by norm_num)).norm
    have bound : ∀ᶠ p in 𝓝 (face h x), ∀ i, ‖B i p‖ ≤ max D (D*L) ∧
        ‖fderiv ℝ (B i) p‖ ≤ max D (D*L) := by
      have small : ∀ᶠ p in 𝓝 (face h x), ‖fderiv ℝ (flatten h) p‖ < L :=
        cont.tendsto.eventually (gt_mem_nhds (show ‖fderiv ℝ (flatten h) (face h x)‖ < L
          from lt_add_one _))
      filter_upwards [cf.eventually ev,ch.eventually ah.eventually_analyticAt,small] with p s d l i
      refine ⟨(s i).2.2.1.trans (le_max_left _ _),le_trans ?_ (le_max_right _ _)⟩
      unfold B
      rw [fderiv_comp _ ((s i).1.differentiableAt (by norm_num))
        (flatten_diff d.differentiableAt).differentiableAt]
      exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
        (mul_le_mul (s i).2.2.2 l.le (norm_nonneg _) ((norm_nonneg _).trans (s i).2.2.2))
    obtain ⟨U,sub,ou,mem⟩ := _root_.mem_nhds_iff.mp bound
    refine ⟨Ω ∩ U,B,max D (D*L),op.inter ou,⟨m,mem⟩,fun i => ?_,fun _ hp => sub hp.2,val⟩
    exact ⟨op.inter ou,(v i).contDiffOn.mono inter_subset_left,
      fun p hp => (v i).div_eq_zero p hp.1,fun p hp => (v i).curl_eq_zero p hp.1⟩
  let I := ContinuousLinearMap.inl ℝ Plane ℝ
  have ci : Tendsto I (𝓝 x) (𝓝 (x,0)) := I.continuous.tendsto _
  filter_upwards [ci.eventually ev,ah.eventually_analyticAt,compat.eventually_nhds,
    init.eventually_nhds] with y s dh u i k
  have dy := (s k).1.differentiableAt (by norm_num)
  have eq := equations (p := face h y) (Y := Y k) dh.differentiableAt
    (by rw [flatten_face]; exact dy) (by rw [flatten_face]; exact (s k).2.1)
  have de (v : Plane) : fderiv ℝ (Y k) (y,0) (v,0) = fderiv ℝ (X k) y v := by
    have e : X k =ᶠ[𝓝 y] Y k ∘ I := i.mono fun _ j => (j k).symm
    exact DFunLike.congr_fun ((dy.hasFDerivAt.comp y I.hasFDerivAt).congr_of_eventuallyEq e).fderiv.symm v
  unfold B
  rw [eq.2.2,flatten_face,horizontal_face,de,de]
  exact sub_eq_zero.mpr (dual_closed dh (u.self_of_nhds k).1 (u.self_of_nhds k).2.1
    (u.mono fun _ j => (j k).2.2))

end PlasmaLean.Circular.Construction.Flow.Cauchy
