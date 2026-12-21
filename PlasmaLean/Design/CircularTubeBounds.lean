/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularTubeExtension
public import PlasmaLean.Design.CircularTubeVariation
public import PlasmaLean.Design.CircularTubeTangent

/-! # Uniform tube estimates for all close trial curves -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow
open Set Filter Topology Fields MeasureTheory Real
open scoped Interval
open PolynomialField Vacuum Design.RationalStellarator Real Rotation
open Harmonic Axis Control Forms Contract CircleEquation
open PlasmaLean.Circular.CoilControl.Newton

namespace RotationSeries

variable {τ s r : ℝ} {E : Plane → Plane} {g : InvariantGraph τ s r E}
  {P : Angles → Angles} {q : Angles → ℂ}

theorem Extension.bounds (h : Extension g P q) (input : CircleInput τ s r E) :
    ∃ M J d : ℝ, 1 ≤ M ∧ 0 < d ∧ d ≤ 1/4 ∧
    ∀ (Y : ℂ → Angles) (w e : ℝ),
      Trial P Y q g.H (fun t => r+g.V t) (shift τ s r) (divisorScale τ s) M w d e →
      Tube P Y q (shift τ s r) w M (divisorScale τ s) J d := by
  obtain ⟨D,B,pD,cover⟩ := h.cover input
  obtain ⟨T,tangent⟩ := Trial.tangent_bounds g input
  let M := max 1 (max B T)
  have hm : 1 ≤ M := le_max_left _ _
  have bm : B ≤ M := (le_max_left B T).trans (le_max_right _ _)
  have tm : T ≤ M := (le_max_right B T).trans (le_max_right _ _)
  have pm := zero_lt_one.trans_le hm
  let d := min (1/4) (min (D/2) (D/M))
  have pd : 0 < d := by unfold d; positivity
  have md : d ≤ 1/4 := min_le_left _ _
  have half : d ≤ D/2 := (min_le_right _ _).trans (min_le_left _ _)
  have tiny : M*d ≤ D := (le_div_iff₀' pm).mp ((min_le_right _ _).trans (min_le_right _ _))
  have ht := input.1
  have hs := input.2.1
  have pg : 0 < divisorScale τ s := by unfold divisorScale; positivity
  have patch (t : ℝ) (y) (hy : y ∈ Metric.closedBall (embedPoint (g.X t)) D) :=
    (cover t y hy).mono bm
  refine ⟨M,M/divisorScale τ s,d,hm,pd,md,?_⟩
  intro Y w e x
  have atY (z : ℂ) (hz : |z.im| < w) : Patch P q (Y z) M :=
    patch z.re _ (Metric.mem_closedBall.mpr (by
      rw [dist_eq_norm]; exact (x.close z hz).trans (by linarith)))
  have tan := tangent x md
  refine ⟨⟨hm,x.hol,fun z hz => (atY z hz).dp,fun z hz => (tan z hz).1,
    fun z hz => (atY z hz).nz,fun z hz => (tan z hz).2.2.trans tm,
    fun z hz => (atY z hz).den,fun z hz => (tan z hz).2.1.trans tm,
    fun z hz => (atY z hz).inv,fun z hz => (atY z hz).ret,fun z hz => (atY z hz).law,?_⟩,
    (div_pos pm pg).le,pd,fun z hz => (atY z hz).dq,?_⟩
  · intro z hz
    have eq : P (embedPoint (g.X z.re)) = embedPoint (g.X (z.re+shift τ s r)) := by
      rw [h.agree _ (Ioo_subset_Icc_self (g.interior input.2.2.1 _))]
      exact congrArg embedPoint (g.equation z.re)
    refine patch_variation (patch _) (patch _) eq pm.le (by linarith) tiny (x.close z hz) ?_
    simpa [InvariantGraph.X] using x.close (z+(shift τ s r : ℂ)) (by simpa using hz)
  · intro z hz y hy
    have cy : y ∈ Metric.closedBall (embedPoint (g.X z.re)) D := by
      rw [Metric.mem_closedBall,dist_eq_norm]
      have dy := Metric.mem_closedBall.mp hy
      rw [dist_eq_norm] at dy
      exact (norm_sub_le_norm_sub_add_norm_sub _ (Y z) _).trans
        ((add_le_add dy (x.close z hz)).trans (by linarith))
    have a := patch _ _ cy
    rw [mul_div_cancel₀ _ pg.ne']
    exact ⟨a.dp,a.dd,a.second⟩

end RotationSeries

end PlasmaLean.Circular.Construction.Flow
