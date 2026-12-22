/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingSweepChart

/-! # Complex sweeps of a phase-normalized strip family -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow
open Set Filter Topology Fields MeasureTheory Real
open scoped Interval
open PolynomialField Vacuum Design.RationalStellarator Real Rotation
open Harmonic Axis Control Forms Contract CircleEquation
open PlasmaLean.Circular.CoilControl.Newton

namespace Persist
open Metric PhaseData Stress

variable {p : Poly} {F : Flow p (2*π)} {R z : ℝ → ℝ → ℝ} {ι : ℝ}
  {V : Set Space} {B : Space → Space} {σ c τ β x : ℝ}
  {f : ℝ → ℝ} {r : ℝ} {H : ℝ ≃o ℝ} {d : SectionWitness F R z ι}

open CoilControl

open RotationSeries

open PlasmaLean.Circular.Construction.Flow.Cauchy


def AnalyticMetric (m : ComplexMetric) (z : Angles) :=
  AnalyticAt ℂ m.a z ∧ AnalyticAt ℂ m.b z ∧ AnalyticAt ℂ m.c z ∧ AnalyticAt ℂ m.e z

theorem complexInduced_analytic {K G : Angles → Vector3} {z : Angles}
    (a : AnalyticAt ℂ K z) (b : AnalyticAt ℂ G z) (nz : gram K z ≠ 0) :
    AnalyticMetric (complexInduced K G) z := by
  have col (v : Angles) : AnalyticAt ℂ (movingAxis K v) z :=
    ((a.fderiv.contDiffAt (n := ⊤)).clm_apply contDiffAt_const).analyticAt
  have dot {A B : Angles → Vector3} (aa : AnalyticAt ℂ A z) (ab : AnalyticAt ℂ B z) :
      AnalyticAt ℂ (fun q => dot3 (A q) (B q)) z := by
    have m (j : Fin 3) : AnalyticAt ℂ (fun q => A q j * B q j) z :=
      (((ContinuousLinearMap.proj j : Vector3 →L[ℂ] ℂ).analyticAt _).comp aa).mul
        (((ContinuousLinearMap.proj j : Vector3 →L[ℂ] ℂ).analyticAt _).comp ab)
    exact ((m 0).add (m 1)).add (m 2)
  have l := dot (col (1,0)) (col (1,0))
  have m := dot (col (1,0)) (col (0,1))
  have n := dot (col (0,1)) (col (0,1))
  have g : AnalyticAt ℂ (gram K) z := (l.mul n).sub (m.mul m)
  exact ⟨n.mul (g.inv nz),m.neg.mul (g.inv nz),l.mul (g.inv nz),dot b b⟩

structure SweepChart (O : Set (ℂ × Angles)) (M : ℝ) (G : ℂ × Angles → Vector3) : Prop where
  analytic : AnalyticOnNhd ℂ G O
  bd : ∀ p ∈ O, ‖G p‖ ≤ M
  lip : ∀ p ∈ O, ∀ q ∈ O, ‖G p-G q‖ ≤ M*‖p-q‖

theorem PinnedStrip.metric {W : Set ℝ} {U S : Set Angles}
    {Y : ℝ → ℂ → Angles} {γ b D δ : ℝ} {T : Plane → Plane}
    {G L : ℂ × Angles → Vector3} {O : Set (ℂ × Angles)}
    (h : PinnedStrip T H f (offset d x) γ r b D δ Y)
    (win : ∀ y ∈ W, |offset d y-offset d x| < δ ∧ offset d y/(2*π) ∈ retained γ 6)
    (ins : ∀ y ∈ W, ∀ z ∈ U, |((y:ℂ)*z.2-z.1).im| < b ∧ (z.2,sweepArg d Y y z) ∈ O)
    {A M : ℝ} (pa : 0 ≤ A) (pm : 0 ≤ M) (tm : ∀ z ∈ U, ‖z.2‖ ≤ M)
    (sl : ∀ y ∈ W, ∀ t : ℂ, |t.im| < b → ‖deriv (Y (offset d y)) t‖ ≤ A)
    (ag : SweepChart O M G) (al : SweepChart O M L)
    {ρ : ℝ} (pr : 0 < ρ) (sub : ∀ z ∈ S, ball z ρ ⊆ U)
    (pc : 0 < c) (low : ∀ y ∈ W, ∀ z ∈ S, c ≤ ‖gram (sweepLift d Y G y) z‖) :
    MetricLip W S (sweepMetric d Y G L) ∧
    ∀ y ∈ W, ∀ z ∈ S, AnalyticMetric (sweepMetric d Y G L y) z := by
  have ak := h.sweep_analytic (G := G) win (U := U) fun y wy z uz =>
    ⟨(ins y wy z uz).1,ag.analytic _ (ins y wy z uz).2⟩
  have ab := h.sweep_analytic (G := L) win (U := U) fun y wy z uz =>
    ⟨(ins y wy z uz).1,al.analytic _ (ins y wy z uz).2⟩
  have k := h.sweep win ins pa pm tm sl ag.bd ag.lip
  have g := h.sweep win ins pa pm tm sl al.bd al.lip
  refine ⟨k.metric g ak pr sub pc low,?_⟩
  intro y wy z sz
  have uz := sub z sz (mem_ball_self pr)
  exact complexInduced_analytic (ak y wy z uz) (ab y wy z uz)
    (norm_pos_iff.mp (pc.trans_le (low y wy z sz)))

end Persist
end PlasmaLean.Circular.Construction.Flow
