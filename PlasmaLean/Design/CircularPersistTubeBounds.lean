/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularPersistTrial
public import PlasmaLean.Design.CircularPersistTangent

/-! # Tube estimates for all nearby trial curves and angular shifts -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow
open Set Filter Topology Fields MeasureTheory Real
open scoped Interval
open PolynomialField Vacuum Design.RationalStellarator Real Rotation
open Harmonic Axis Control Forms Contract CircleEquation
open PlasmaLean.Circular.CoilControl.Newton

namespace Persist
open Metric

open RotationSeries

variable {S : Set Plane} {T : Plane → Plane} {ρ : Plane → ℝ}
  {P : Angles → Angles} {q : Angles → ℂ} {Y : ℝ → Plane} {X : ℂ → Angles} {Ω : ℝ}
  {H I : ℝ → ℝ} {C N γ : ℝ}

theorem trial_bounds (h : HolPatch S T ρ P q)
    (a : AnalyticOnNhd ℝ (fun t => (H t,I t)) univ)
    (deg : ∀ t, (H (t+2*π),I (t+2*π)) = (H t,I t) + ((2*π,0):Plane))
    (ins : ∀ t, (H t,I t) ∈ S) (rot : ∀ t, T (H t,I t) = (H (t+Ω),I (t+Ω)))
    (low : ∀ t, deriv H t ∈ Icc (1/4:ℝ) 3) (high : ∀ t, |deriv I t| ≤ N)
    (lip : ∀ ω u : ℝ, ‖center H I (u+ω) - center H I (u+Ω)‖ ≤ C*|ω-Ω|)
    (pg : 0 < γ) :
    ∃ M J d : ℝ, 1 ≤ M ∧ 0 < d ∧ d ≤ 1/8 ∧
    ∀ (Y : ℂ → Angles) (ω w e : ℝ), C*|ω-Ω| ≤ d →
      Trial P Y q H I ω γ M w d e → Tube P Y q ω w M γ J d := by
  have cp : Continuous (center H I) := by
    have ca := a.continuous
    exact (Complex.continuous_ofReal.comp ca.fst).prodMk (Complex.continuous_ofReal.comp ca.snd)
  have pe (u) : center H I (u+2*π) = center H I u + ((2*π,0):Angles) := by
    unfold center
    rw [deg]
    simp [embedPoint]
  obtain ⟨D,B,pD,cover⟩ := cover_patch (center H I) cp pe (Patch.periodic h.ret h.den)
    (fun t => h.loc _ (ins t))
  obtain ⟨T',tangent⟩ := tangent_bounds low high
  let M := max 1 (max B T')
  have hm : 1 ≤ M := le_max_left _ _
  have bm : B ≤ M := (le_max_left B T').trans (le_max_right _ _)
  have tm : T' ≤ M := (le_max_right B T').trans (le_max_right _ _)
  have pm := zero_lt_one.trans_le hm
  let d := min (1/8) (min (D/2) (D/2/M))
  have pd : 0 < d := by unfold d; positivity
  have md : d ≤ 1/8 := min_le_left _ _
  have half : d ≤ D/2 := (min_le_right _ _).trans (min_le_left _ _)
  have tiny : M*d ≤ D/2 := (le_div_iff₀' pm).mp ((min_le_right _ _).trans (min_le_right _ _))
  have patch (t : ℝ) (y) (hy : y ∈ Metric.closedBall (center H I t) D) :=
    (cover t y hy).mono bm
  refine ⟨M,M/γ,d,hm,pd,md,?_⟩
  intro Y ω w e small x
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
    have eq : P (center H I z.re) = center H I (z.re+Ω) := by
      unfold center
      rw [h.agree,rot]
    refine patch_variation (d := d+d) (patch _) (patch _) eq pm.le (by linarith)
      (by rw [mul_add]; linarith) ((x.close z hz).trans (by linarith)) ?_
    apply (norm_sub_le_norm_sub_add_norm_sub _ (center H I (z.re+ω)) _).trans
    exact add_le_add (by simpa [center] using x.close (z+ω) (by simpa using hz))
      ((lip ω z.re).trans small)
  · intro z hz y hy
    have cy : y ∈ Metric.closedBall (center H I z.re) D := by
      rw [Metric.mem_closedBall,dist_eq_norm]
      have dy := Metric.mem_closedBall.mp hy
      rw [dist_eq_norm] at dy
      exact (norm_sub_le_norm_sub_add_norm_sub _ (Y z) _).trans
        ((add_le_add dy (x.close z hz)).trans (by linarith))
    have a := patch _ _ cy
    rw [mul_div_cancel₀ _ pg.ne']
    exact ⟨a.dp,a.dd,a.second⟩

end Persist

end PlasmaLean.Circular.Construction.Flow
