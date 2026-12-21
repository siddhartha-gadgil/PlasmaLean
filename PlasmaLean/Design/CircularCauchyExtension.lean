/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularCauchyVacuum
public import PlasmaLean.Design.CircularCauchyDual

/-! # Local vacuum extension of analytic compatible data on a graph -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow
open Set Filter Topology Fields MeasureTheory Real
open scoped Interval
open PolynomialField Vacuum Design.RationalStellarator Real Rotation
open Harmonic Axis Control Forms Contract CircleEquation
open PlasmaLean.Circular.CoilControl.Newton

namespace Cauchy

open Metric

open scoped InnerProductSpace

theorem graph_extension {h F : Plane → ℝ} {X : Plane → Space} {x : Plane}
    (ah : AnalyticAt ℝ h x) (af : AnalyticAt ℝ F x) (ax : AnalyticAt ℝ X x)
    (dual : ∀ᶠ y in 𝓝 x, ∀ v, ⟪X y, fderiv ℝ (face h) y v⟫_ℝ = fderiv ℝ F y v) :
    ∃ (Ω : Set Space) (B : Space → Space), face h x ∈ Ω ∧ VacuumField Ω B ∧
      ∀ᶠ y in 𝓝 x, B (face h y) = X y := by
  have a (v : Plane) : AnalyticAt ℝ (fun y => fderiv ℝ h y v) x :=
    ((ContinuousLinearMap.apply ℝ ℝ v).analyticAt _).comp ah.fderiv
  have am (i) : AnalyticAt ℝ (matrix h i) x := matrices_analytic (a _) (a _) i
  obtain ⟨Y,init,ev⟩ := evolution (am 0) (am 1) ax
  let B := Y ∘ flatten h
  have val : ∀ᶠ y in 𝓝 x, B (face h y) = X y := by
    simpa [B,flatten_face] using init
  have cf : Tendsto (flatten h) (𝓝 (face h x)) (𝓝 (x,0)) := by
    rw [← flatten_face h x]
    exact (flatten_diff (p := face h x) ah.differentiableAt).continuousAt
  have ch : Tendsto horizontal (𝓝 (face h x)) (𝓝 x) := horizontal.continuous.tendsto _
  have sm : ∀ᶠ p in 𝓝 (face h x), ContDiffAt ℝ 2 B p ∧ fieldDiv B p = 0 ∧ transverse B p := by
    filter_upwards [cf.eventually ev,ch.eventually ah.eventually_analyticAt] with p s d
    have eq := equations d.differentiableAt (s.1.differentiableAt (by norm_num)) s.2
    exact ⟨s.1.comp p (flatten_smooth d.contDiffAt),eq.1,eq.2.1⟩
  suffices zero : ∀ᶠ y in 𝓝 x, curlZ B (face h y) = 0 by
    obtain ⟨Ω,m,v⟩ := vacuum_near ah.continuousAt sm zero
    exact ⟨Ω,B,m,v,val⟩
  let I := ContinuousLinearMap.inl ℝ Plane ℝ
  have ci : Tendsto I (𝓝 x) (𝓝 (x,0)) := I.continuous.tendsto _
  filter_upwards [ci.eventually ev,ah.eventually_analyticAt,af.eventually_analyticAt,
    ax.eventually_analyticAt,dual.eventually_nhds,init.eventually_nhds] with y s dh df dx u i
  have dy := s.1.differentiableAt (by norm_num)
  have eq := equations (p := face h y) (Y := Y) dh.differentiableAt
    (by rw [flatten_face]; exact dy) (by rw [flatten_face]; exact s.2)
  have de (v : Plane) : fderiv ℝ Y (y,0) (v,0) = fderiv ℝ X y v := by
    have e : X =ᶠ[𝓝 y] Y ∘ I := i.mono fun _ j => j.symm
    exact DFunLike.congr_fun ((dy.hasFDerivAt.comp y I.hasFDerivAt).congr_of_eventuallyEq e).fderiv.symm v
  unfold B
  rw [eq.2.2,flatten_face,horizontal_face,de,de]
  exact sub_eq_zero.mpr (dual_closed dh df dx u)

end Cauchy

end PlasmaLean.Circular.Construction.Flow
