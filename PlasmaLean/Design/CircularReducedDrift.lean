/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularEnergyBand
public import PlasmaLean.Design.CircularPhaseForm
public import PlasmaLean.Theory.Circular.PhaseCharacteristic
public import PlasmaLean.Theory.Circular.DriftNontrivial

/-! # Finite-cycle confinement on the reduced energy shell

The ordered section coordinates are radius offset and height. Their
oriented normal is minus the toroidal unit vector. The shell model
uses this signed launch flux and the parallel velocity one-form. -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction
open PolynomialField Vacuum Design.RationalStellarator Real Rotation
open Set Harmonic Axis Filter Control
open scoped Topology

namespace Flow
variable {p : Poly} {θ : ℝ} {g : Flow p π}

/-- Signed flux in ordered launch coordinates. -/
def labelFlux (p : Poly) (z : Plane) := -weight p z

namespace PhaseData
variable (D : PhaseData g θ)

/-- The regular shell equation and mirror bounds in a common neighborhood. -/
def Shell (ε : ℝ) (x : ℝ × ℝ × Plane) : Prop :=
  labelFlux p x.2.2 + ε * phaseCurl D.form x ≠ 0 ∧
  D.angle x ∈ Ioo (-π) π ∧ D.velocity x ^ 2 / 2 = g.energyGap (D.angle x,x.2) ∧
  ∀ w : ℝ × Plane, phaseSkew D.density D.form (labelFlux p) ε x
    (1,ε • phaseSlope D.density D.form (labelFlux p) (x.1,ε,x.2)) w = 0

/-- Every point of the nearby cylinder is regular, including zero parallel speed. -/
theorem regular (hh : IsHarmonic p) (hp : Seed.Fits p) :
    ∀ᶠ q in 𝓝 ((0:ℝ),2-cos θ,(0:Plane)), ∀ u ∈ Icc 0 (2*π), D.Shell q.1 (u,q.2) := by
  have cr : ContinuousAt (labelFlux p) 0 := (weight_axis_regular p 0).continuousAt.neg
  have nz : labelFlux p 0 ≠ 0 := by simp [labelFlux,weight_axis hp]
  have t : Tendsto Prod.snd (𝓝 ((0:ℝ),2-cos θ,(0:Plane))) (𝓝 (2-cos θ,(0:Plane))) :=
    continuousAt_snd
  filter_upwards [phase_regular (fun u _ => D.form_smooth hh hp u) cr nz,t.eventually D.near]
    with q reg data u hu
  obtain ⟨lo,ll,rr,hi,eq,dg,pg,_,pw,_⟩ := data
  have mem := phase_mem (ll.trans rr) u
  have orb := phase_orbit (f := fun t => g.energyGap (t,q.2)) (ll.trans rr) eq dg pg pw u
  exact ⟨reg u hu,⟨lo.trans_le mem.1,mem.2.trans_lt hi⟩,orb.2.1,
    phase_characteristic _ _ _ _ _ (reg u hu)⟩

/-- At each fixed off-center launch the first return changes the label
for every sufficiently small nonzero scale. -/
def Moves (f : ℝ × ℝ × Plane → ℝ → Plane) (a : ℝ) : Prop :=
  ∃ c : ℝ → Plane, c a = 0 ∧ ContinuousAt c a ∧
    ∀ᶠ x in 𝓝 (a,(0:Plane)), fderiv ℝ (fun y => g.energyAction (x.1,y)) (c x.1) = 0 ∧
      (x.2 ≠ c x.1 → ∀ᶠ ε in 𝓝[≠] (0:ℝ), f (ε,x) (2*π) ≠ x.2)

/-- One family of arcs for the whole neighborhood. -/
def Confined (f : ℝ × ℝ × Plane → ℝ → Plane) : Prop :=
  let a := 2-cos θ
  TangentReturn g.energyAction a (fun q => f q (2*π)) ∧
  Moves (g := g) f a ∧ ReturnHorizon (fun q => f q (2*π)) a ∧
  ArcHorizon (phaseSlope D.density D.form (labelFlux p)) a f ∧
  ∀ᶠ q in 𝓝 ((0:ℝ),a,(0:Plane)), ∀ u ∈ Icc 0 (2*π), D.Shell q.1 (u,q.2)

theorem confined (hh : IsHarmonic p) (hp : Seed.Fits p)
    (pk : g.PeakBand (2-cos θ)) (cj : ContDiffAt ℝ 2 g.energyAction (2-cos θ,0)) :
    ∃ f, D.Confined f := by
  let a := 2-cos θ
  have cr (n : ℕ) : ContDiffAt ℝ n (labelFlux p) 0 := (weight_axis_regular p n).neg
  have nz : labelFlux p 0 ≠ 0 := by simp [labelFlux,weight_axis hp]
  obtain ⟨c,m,δ,R,peak,pd,pr,band⟩ := pk
  obtain ⟨f,tr,av,h,arc⟩ := phase_confinement (fun u _ => D.density_smooth u)
    (fun u _ => D.form_smooth hh hp u) D.density_integral D.form_periodic
    (by positivity) cr nz peak cj
  refine ⟨f,tr,⟨c,peak.center,(peak.regular 0).continuousAt,?_⟩,h,arc,D.regular hh hp⟩
  have t : Tendsto (fun x : ℝ × Plane => ((0:ℝ),x)) (𝓝 (a,0)) (𝓝 (0,a,0)) :=
    tendsto_const_nhds.prodMk_nhds tendsto_id
  have s : Tendsto Prod.snd (𝓝 (a,(0:Plane))) (𝓝 (0:Plane)) := continuousAt_snd
  have b : Tendsto Prod.fst (𝓝 (a,(0:Plane))) (𝓝 a) := continuousAt_fst
  filter_upwards [tr.base,av,t.eventually (tr.smooth.eventually (by norm_num)),
    s.eventually ((cr 0).continuousAt.eventually_ne nz),s.eventually (Metric.ball_mem_nhds _ pr),
    b.eventually (Ioo_mem_nhds (sub_lt_self a pd) (lt_add_of_pos_right a pd))]
    with x base avg sm flux ball ib
  obtain ⟨hc,crit,bound⟩ := band x.1 ib
  refine ⟨crit,fun ne => ?_⟩
  apply nontrivial_return (sm.differentiableAt (by norm_num)) base avg flux (by positivity)
  apply differential_off_center (hc.trans (half_lt_self pr)) (by simpa using ball) ne crit
  intro w hw v hv
  exact ((bound w hw).2 v).trans_lt
    (mul_neg_of_neg_of_pos (neg_neg_of_pos peak.positive) (sq_pos_of_pos (norm_pos_iff.mpr hv)))

end PhaseData
end Flow

/-- A single field has magnetic stability, mirror bounces and nontrivial
confined returns for the reduced phase equation. -/
theorem reduced_drift_construction :
    ∃ (θ s A B τ : ℝ), s ∈ Ioo (-θ) θ ∧ 0 < A ∧ 0 < B ∧ θ ∈ Ioo 0 π ∧
      300*π/11 ≤ |τ| ∧ ∃ (p : Poly) (k : ℝ), (k = 0 ∨ k = 1) ∧
      ∀ y : ℝ, ∃ b : Program, quartic θ s b = y ∧
      let q := p + Control.tail k b
      IsHarmonic q ∧ Seed.Fits q ∧ VacuumField domain (target q) ∧
      (∃ f : Flow q π, let a := 2-cos θ
        (∀ n : ℕ, ContDiffAt ℝ n f.energyAction (a,0)) ∧
        f.PeakBand a ∧ f.BounceBand a ∧ (∃ D : Flow.PhaseData f θ, ∃ h, D.Confined h)) ∧
      Nonempty (Flow q (2*π)) ∧ ∀ F : Flow q (2*π),
        F.MagneticTwist A B τ ∧
        F.RotatingSections τ ∧ F.NestedSections ∧ F.StableAxis := by
  obtain ⟨θ,s,A,B,τ,hs,hA,hB,ht,hm,p,k,hk,sel⟩ := energy_band_construction
  refine ⟨θ,s,A,B,τ,hs,hA,hB,ht,hm,p,k,hk,?_⟩
  intro y
  obtain ⟨b,hy,ih,iq,hv,⟨f,cj,peak,bounce,_⟩,existsFlow,all⟩ := sel y
  obtain ⟨D⟩ := f.phase_data ih iq ht
  exact ⟨b,hy,ih,iq,hv,⟨f,cj,peak,bounce,D,D.confined ih iq peak
    (by simpa using cj 2)⟩,existsFlow,all⟩

end PlasmaLean.Circular.Construction
