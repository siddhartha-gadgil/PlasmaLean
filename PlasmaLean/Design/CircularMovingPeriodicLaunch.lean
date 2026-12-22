/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingPeriodicData
public import PlasmaLean.Design.CircularMovingSweepInside
public import PlasmaLean.Design.CircularMovingTravelCentral

/-! # One physical family supplies all six holomorphic coefficients -/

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


variable {W : Set ℝ} {U S : Set Angles} {Y : ℝ → ℂ → Angles}
  {γ b D δ : ℝ}

theorem SweepLip.restrict {E : Type} [NormedAddCommGroup E] {Z : ℝ → Angles → E}
    (h : SweepLip W S Z) {W' : Set ℝ} (sub : W' ⊆ W) : SweepLip W' S Z := by
  obtain ⟨M,pm,bd,lip⟩ := h
  exact ⟨M,pm,fun y hy => bd y (sub hy),fun y hy l hl => lip y (sub hy) l (sub hl)⟩

theorem PinnedStrip.periodic_data (pin : PinnedStrip (lifted d (back B (2*π))) H f (offset d x) γ r b D δ Y)
    (mark : ∀ᶠ y in 𝓝 x, y ∈ retained γ 3 →
      Nonempty (MarkedSeed (stripSurface d B Y y) (B ∘ stripSurface d B Y y) y β))
    (vac : VacuumField V B) (cf : Continuous f)
    (ok : ∀ q ∈ band f r, Travels V B (2*π) (d.chart.C q) ∧ Twists d (back B (2*π)) σ c q)
    (pg : 0 < γ) (pb : 0 < b) (pD : 0 < D) (pd : 0 < δ) (hx : x ∈ retained γ 3) :
    let k := stripSurface d B Y
    ∃ (a s : ℝ) (J : ℝ → Label), 0 < a ∧ 0 < s ∧
      (∀ y ∈ threeWindow γ a x, ∃ h : MarkedSeed (k y) (B ∘ k y) y β, J y = h.F) ∧
      PeriodicData (threeWindow γ a x) (fun y => induced (k y) (B ∘ k y)) J s := by
  intro k
  obtain ⟨O,M,G,L,op,pm,chart,ag,al,ch,field⟩ := pin.charts vac ok pg pd hx
  obtain ⟨w,A,ε,ρ,U,S,pw,pa,pe,pr,h,ou,cu,os,cs,sub,tm,win,ins,sl⟩ :=
    pin.inside pb pD pd pg hx op chart
  let W := threeWindow γ ε x
  have mx : x ∈ W := ⟨hx,by simp [pe.le]⟩
  have ak := h.sweep_analytic (G := G) win (U := U) fun y wy z uz =>
    ⟨(ins y wy z uz).1,ag.analytic _ (ins y wy z uz).2⟩
  have inner (y) (hy : y ∈ W) (p) (hp : p ∈ box) :
      ∀ᶠ z : Plane in 𝓝 p, ((z.2:ℂ),sweepArg d Y y (embedPoint z)) ∈ O := by
    have ct : Continuous embedPoint := by unfold embedPoint; fun_prop
    filter_upwards [ct.continuousAt (ou.mem_nhds (cu hp))] with z hz
    exact (ins y hy _ hz).2
  have sw (y) (hy : y ∈ W) := by
    obtain ⟨lift,_,band⟩ := h.2.1 _ (win y hy)
    exact sweep_launch d vac (band_open cf r) ok lift.1.1 band lift.1.2.2.2.1
  have agree (y) (hy : y ∈ W) (seed : MarkedSeed (k y) (B ∘ k y) y β) (p) (hp : p ∈ box) :=
    sweepMetric_real ch field hp (h.2.1 _ (win y hy)).1.2.1 (inner y hy p hp) (sw y hy)
      (ak y hy _ (cu hp)).differentiableAt (seed.ak p trivial).differentiableAt
  obtain ⟨η,pη,get⟩ := Metric.eventually_nhds_iff.mp mark
  obtain ⟨seed⟩ := (get (y := x) (by simpa using pη) hx)
  have pm' : 0 ≤ max M (π+1) := pm.le.trans (le_max_left _ _)
  have tm' (z) (hz : z ∈ U) := (tm z hz).trans (le_max_right M (π+1))
  obtain ⟨S',l',os',cs',ss',pl,lip,an⟩ := h.near_metric mx win ins pa.le pm' tm' sl
    ag.raise al.raise pr sub os cs seed.imm (agree x mx seed)
  let a := min ε (min (η/2) (l'/2))
  let W' := threeWindow γ a x
  have shrink {y} (hy : y ∈ W') : y ∈ W ∩ ball x l' ∧ dist y x < η := by
    have b := le_min_iff.mp (show |y-x| ≤ a from hy.2)
    have u := le_min_iff.mp b.2
    exact ⟨⟨⟨hy.1,b.1⟩,by rw [mem_ball,Real.dist_eq]; linarith⟩,by rw [Real.dist_eq]; linarith⟩
  have shr : W' ⊆ W ∩ ball x l' := fun _ hy => (shrink hy).1
  have seeds (y) (hy : y ∈ W') : ∃ J : Label, ∃ h : MarkedSeed (k y) (B ∘ k y) y β, J = h.F := by
    obtain ⟨m⟩ := (get (shrink hy).2 hy.1)
    exact ⟨_,m,rfl⟩
  choose! J mk using seeds
  have lift : MetricLip W' S' (sweepMetric d Y G L) :=
    ⟨lip.1.restrict shr,lip.2.1.restrict shr,lip.2.2.1.restrict shr,lip.2.2.2.restrict shr⟩
  have aux := h.covectors win ins pa.le pm' tm' sl ag.raise al.raise pr sub
  have result : ∃ s : ℝ, 0 < s ∧ PeriodicData W' (fun y => induced (k y) (B ∘ k y)) J s := by
    apply Persist.periodic_data lift os' cs' (fun y hy => an y (shr hy)) mk
      (fun y hy => agree y (shr hy).1 (mk y hy).choose)
    intro v
    obtain ⟨ll,aa⟩ := aux (embedPoint v)
    refine ⟨_,(ll.mono ss').restrict (show W' ⊆ W from fun y hy => (shr hy).1),
      fun y hy z hz => aa y (shr hy).1 z (ss' hz),?_⟩
    intro y hy p hp
    obtain ⟨m,e⟩ := mk y hy
    rw [e]
    have wy := (shr hy).1
    exact sweepCovector_real ch field hp (h.2.1 _ (win y wy)).1.2.1 (inner y wy p hp)
      (sw y wy) (ak y wy _ (cu hp)).differentiableAt m v
  obtain ⟨s,ps,bundle⟩ := result
  exact ⟨a,s,J,by unfold a; positivity,ps,mk,bundle⟩

end Persist
end PlasmaLean.Circular.Construction.Flow
