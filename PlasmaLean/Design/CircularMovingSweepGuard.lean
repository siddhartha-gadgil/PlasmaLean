/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingSweepSlope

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


variable {W : Set ℝ} {U S : Set Angles} {K G : ℝ → Angles → Vector3}

theorem gram_ne_of_agrees {P Q : Angles → Vector3} {k g : Map3} {p : Plane}
    (a : AgreesMetric (complexInduced P Q) (induced k g) p)
    (imm : ∀ z, Function.Injective (fderiv ℝ k z)) : gram P (embedPoint p) ≠ 0 := by
  intro h
  have e := a.2.2.1
  simp only [complexInduced,h,inv_zero,mul_zero] at e
  exact (induced_pos (B := g) imm).1 p |>.ne (Complex.ofReal_injective (by rw [Complex.ofReal_zero,e]))

theorem SweepLip.guard (a : SweepLip W U K)
    (ak : ∀ y ∈ W, AnalyticOnNhd ℂ (K y) U)
    {r : ℝ} (pr : 0 < r) (sub : ∀ z ∈ S, ball z r ⊆ U)
    (hx : x ∈ W) (op : IsOpen S) (cover : MapsTo embedPoint box S)
    (nz : ∀ p ∈ box, gram (K x) (embedPoint p) ≠ 0) :
    ∃ (O : Set Angles) (c ε : ℝ), IsOpen O ∧ MapsTo embedPoint box O ∧ O ⊆ S ∧
      0 < c ∧ 0 < ε ∧ ∀ y ∈ W ∩ ball x ε, ∀ z ∈ O, c ≤ ‖gram (K y) z‖ := by
  have u := a.axis ak pr sub (1,0)
  have v := a.axis ak pr sub (0,1)
  have m := u.dot v
  have j : SweepLip W S (fun y z => gram (K y) z) :=
    ((u.dot u).mul (v.dot v)).add (m.mul m).neg
  obtain ⟨M,pm,_,lip⟩ := j
  let E := embedPoint '' box
  have cp : IsCompact E :=
    (isCompact_Icc.prod isCompact_Icc).image (show Continuous embedPoint by unfold embedPoint; fun_prop)
  have ne : E.Nonempty :=
    ⟨_,⟨(0,0),by simp [box,pi_pos.le],rfl⟩⟩
  have es : E ⊆ S := image_subset_iff.mpr cover
  have cn : ContinuousOn (fun z => ‖gram (K x) z‖) S := by
    intro z hz
    have an := ak x hx z (sub z hz (mem_ball_self pr))
    have df := an.fderiv.continuousAt
    have cc : Continuous (fun L : Angles →L[ℂ] Vector3 =>
        ‖dot3 (L (1,0)) (L (1,0)) * dot3 (L (0,1)) (L (0,1)) -
          dot3 (L (1,0)) (L (0,1))*dot3 (L (1,0)) (L (0,1))‖) := by
      unfold dot3; fun_prop
    exact (cc.continuousAt.comp df).continuousWithinAt
  obtain ⟨p,hp,low⟩ := cp.exists_isMinOn ne (cn.mono es)
  let c := ‖gram (K x) p‖ / 4
  have pc : 0 < c := by
    obtain ⟨q,hq,e⟩ := hp
    exact div_pos (norm_pos_iff.mpr (e ▸ nz q hq)) (by norm_num)
  let O := S ∩ {z | 2*c < ‖gram (K x) z‖}
  have oo : IsOpen O := by
    apply isOpen_iff_mem_nhds.mpr
    intro z hz
    exact inter_mem (op.mem_nhds hz.1)
      ((cn.continuousAt (op.mem_nhds hz.1)).eventually (lt_mem_nhds hz.2))
  refine ⟨O,c,c/(M+1),oo,?_,inter_subset_left,pc,by positivity,?_⟩
  · intro q hq
    refine ⟨cover hq,?_⟩
    have le : ‖gram (K x) p‖ ≤ ‖gram (K x) (embedPoint q)‖ := low (mem_image_of_mem _ hq)
    change 2*c < _
    unfold c at *
    linarith
  intro y hy z hz
  have small : |y-x| < c/(M+1) := by simpa [mem_ball,Real.dist_eq] using hy.2
  have e := lip y hy.1 x hx z hz.1
  have t : 2*c < ‖gram (K x) z‖ := hz.2
  have w := abs_le.mp (abs_norm_sub_norm_le (gram (K y) z) (gram (K x) z))
  nlinarith [(lt_div_iff₀ (by positivity : 0 < M+1)).mp small,abs_nonneg (y-x),w.1]

theorem PinnedStrip.near_metric {Y : ℝ → ℂ → Angles} {γ b D δ : ℝ} {T : Plane → Plane}
    {G L : ℂ × Angles → Vector3} {O : Set (ℂ × Angles)}
    (h : PinnedStrip T H f (offset d x) γ r b D δ Y) (hx : x ∈ W)
    (win : ∀ y ∈ W, |offset d y-offset d x| < δ ∧ offset d y/(2*π) ∈ retained γ 6)
    (ins : ∀ y ∈ W, ∀ z ∈ U, |((y:ℂ)*z.2-z.1).im| < b ∧ (z.2,sweepArg d Y y z) ∈ O)
    {A M : ℝ} (pa : 0 ≤ A) (pm : 0 ≤ M) (tm : ∀ z ∈ U, ‖z.2‖ ≤ M)
    (sl : ∀ y ∈ W, ∀ t : ℂ, |t.im| < b → ‖deriv (Y (offset d y)) t‖ ≤ A)
    (ag : SweepChart O M G) (al : SweepChart O M L)
    {ρ : ℝ} (pr : 0 < ρ) (sub : ∀ z ∈ S, ball z ρ ⊆ U)
    (op : IsOpen S) (cover : MapsTo embedPoint box S)
    {k g : Map3} (imm : ∀ z, Function.Injective (fderiv ℝ k z))
    (agree : ∀ p ∈ box, AgreesMetric (sweepMetric d Y G L x) (induced k g) p) :
    ∃ (S' : Set Angles) (ε : ℝ), IsOpen S' ∧ MapsTo embedPoint box S' ∧ S' ⊆ S ∧
      0 < ε ∧ MetricLip (W ∩ ball x ε) S' (sweepMetric d Y G L) ∧
      ∀ y ∈ W ∩ ball x ε, ∀ z ∈ S', AnalyticMetric (sweepMetric d Y G L y) z := by
  have ak := h.sweep_analytic (G := G) win (U := U) fun y wy z uz =>
    ⟨(ins y wy z uz).1,ag.analytic _ (ins y wy z uz).2⟩
  have lk := h.sweep win ins pa pm tm sl ag.bd ag.lip
  obtain ⟨S',c,ε,os,co,ss,pc,pe,low⟩ := lk.guard ak pr sub hx op cover
    (fun p hp => gram_ne_of_agrees (agree p hp) imm)
  exact ⟨S',ε,os,co,ss,pe,h.metric (fun y wy => win y wy.1) (fun y wy => ins y wy.1)
    pa pm tm (fun y wy => sl y wy.1) ag al pr (fun z hz => sub z (ss hz)) pc low⟩

end Persist
end PlasmaLean.Circular.Construction.Flow
