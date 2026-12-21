/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularSixRestart

/-! # Paired solutions with linear complex displacement in the frequency difference -/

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

def StripLift (T : Plane → Plane) (H I : ℝ → ℝ) (ω e b : ℝ) (Y : ℂ → Angles) :=
  LiftCurve T H I ω e (traceReal Y) ∧ (∀ t : ℝ, RealPair (Y t)) ∧
    ∀ z : ℂ, |z.im| < b → DifferentiableAt ℂ Y z

theorem close_pair {T : Plane → Plane} {S : Set Plane} {H I : ℝ → ℝ} {ρ : Plane → ℝ}
    {Ω γ ε : ℝ} (prep : PreparedGraph S T ρ H I Ω) (hit : IntersectionData T H I)
    (ah : AnalyticOnNhd ℝ H univ) (ai : AnalyticOnNhd ℝ I univ)
    (ph : ∀ t, H (t+2*π) = H t+2*π) (pi : Function.Periodic I (2*π))
    (low : ∀ t, deriv H t ∈ Icc (1/4:ℝ) 3) (pg : 0 < γ) (pe : 0 < ε) :
    ∃ b D A : ℝ, 0 < A ∧ 0 < b ∧ 0 < D ∧ ∀ᶠ p : Plane in 𝓝 (Ω,Ω),
      p.1/(2*π) ∈ CoilControl.retained γ 6 → p.2/(2*π) ∈ CoilControl.retained γ 6 →
      ∃ Y Z, StripLift T H I p.1 ε b Y ∧ StripLift T H I p.2 ε b Z ∧
        (∀ z : ℂ, |z.im| < b → ‖deriv Y z‖ ≤ A ∧ ‖deriv Z z‖ ≤ A) ∧
        ∀ z : ℂ, |z.im| < b → ‖Z z-Y z‖ ≤ D*|p.2-p.1| := by
  obtain ⟨P,q,X,h,re,init⟩ := prep
  obtain ⟨M,K,J,R,d,w,C,hm,pr,pd,sd,pw,pc,_,start,uniform⟩ := init γ pg
  obtain ⟨A,pa,bound⟩ := Trial.uniform_slope ah ai ph pi
  let b := w/3
  have pb : 0 < b := by unfold b; positivity
  obtain ⟨D,δ,pD,pδ,next⟩ := restart hit h.agree hm pg pr pd pb
    (show 0 ≤ 2*M^4*A/γ by positivity) uniform
  obtain ⟨N,η,pN,pη,first⟩ := restart hit h.agree hm pg pr pd pb pc.le uniform
  have ft : Tendsto (fun p : Plane => (Ω,p.1)) (𝓝 (Ω,Ω)) (𝓝 (Ω,Ω)) :=
    continuousAt_const.prodMk_nhds continuousAt_fst
  let u := min (1/8) ε
  have pu : 0 < u := by unfold u; positivity
  have sm : ∀ᶠ p : Plane in 𝓝 (Ω,Ω), N*|p.1-Ω| < δ ∧ N*|p.1-Ω|+D*|p.2-p.1| < u :=
    ((show Continuous (fun p : Plane => N*|p.1-Ω|) by fun_prop).continuousAt.eventually
      (gt_mem_nhds (by simp [pδ]))).and
    ((show Continuous (fun p : Plane => N*|p.1-Ω|+D*|p.2-p.1|) by fun_prop).continuousAt.eventually
      (gt_mem_nhds (by simp [pu])))
  refine ⟨b,D,A,pa,pb,pD,?_⟩
  filter_upwards [ft.eventually first,next,sm] with p f g small
  intro hf hg
  have x := start p.1 _ le_rfl
  have x' := x.restrict_width (show (b+b)+b ≤ w by unfold b; linarith)
  obtain ⟨Y,y,ny,ey⟩ := f hf (s := d-d/4) (show 0 < b+b by positivity)
    (by linarith) (by linarith) pη.le (x'.weaken (by linarith)) (x.close_zero pw re)
  simp only [zero_add] at ny
  obtain ⟨Z,z,nz,ez⟩ := g hg (s := d) pb (by linarith) le_rfl small.1.le
    (y.retarget pg hm (bound y (by linarith)) p.2) ny
  have lift {U : ℂ → Angles} {ω a l s : ℝ} (pl : b ≤ l) (ha : a ≤ u)
      (tr : Trial P U q H I ω γ M l s 0) (cl : CloseGraph U H I a)
      (rot : ∀ z : ℂ, |z.im| < l → P (U z) = U (z+ω)) : StripLift T H I ω ε b U := by
    obtain ⟨ax,dx,lw,eq,near⟩ := real_lift h.agree low ai pi (pb.trans_le pl)
      (ha.trans (min_le_left _ _)) tr cl rot
    have le := ha.trans (min_le_right _ _)
    exact ⟨⟨ax,dx,lw,eq,fun t => ⟨(near t).1.trans le,(near t).2.trans le⟩⟩,tr.real,
      fun v hv => tr.hol v (hv.trans_le pl)⟩
  exact ⟨Y,Z,lift (by linarith) ((le_add_of_nonneg_right (mul_nonneg pD.le
      (abs_nonneg _))).trans small.2.le) y ny (fun v hv => (ey v hv).1),
    lift le_rfl small.2.le z nz (fun v hv => (ez v hv).1),
    fun v hv => ⟨bound y (by linarith) v (by linarith),bound z (by linarith) v hv⟩,
    fun v hv => (ez v hv).2⟩

end Persist

end PlasmaLean.Circular.Construction.Flow
