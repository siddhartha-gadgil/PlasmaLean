/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularPeakBand
public import PlasmaLean.Design.CircularEnergyFactor
public import PlasmaLean.Theory.Circular.PeriodicBounce

/-! # A stable magnetic axis with a band of mirror bounces and moving action peaks -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction
open PolynomialField Vacuum Design.RationalStellarator Real Rotation
open Set Harmonic Axis Filter Control
open scoped Topology

namespace Flow
variable {p : Poly} {θ : ℝ} (g : Flow p π)

/-- Launch and energy vary independently. The equations here describe
the longitudinal motion at zero drift. -/
def BounceBand (a : ℝ) : Prop :=
  ∃ δ R : ℝ, 0 < δ ∧ 0 < R ∧ ∀ b ∈ Ioo (a-δ) (a+δ), ∀ z : Plane, ‖z‖ < R →
    g.u z 0 = z ∧ (∀ t ∈ Icc (-π) π, HasDerivAt (g.u z) (speed p t (g.u z t)) t) ∧
    ∃ l r : ℝ, -π < l ∧ l < 0 ∧ 0 < r ∧ r < π ∧
      PeriodicBounce (fun t => g.energyGap (t,b,z)) (g.flightWeight (b,z)) l r

theorem bounce_band (hh : IsHarmonic p) (hp : Seed.Fits p) (ht : θ ∈ Ioo 0 π) :
    g.BounceBand (2-cos θ) := by
  let a := 2-cos θ
  have ts : Tendsto Prod.snd (𝓝 (a,(0:Plane))) (𝓝 (0:Plane)) := continuousAt_snd
  obtain ⟨R,hr,h⟩ := Metric.mem_nhds_iff.mp
    ((g.energy_factor hh hp ht).and (ts.eventually g.solution))
  refine ⟨R,R,hr,hr,?_⟩
  intro b hb z hz
  have d : dist b a < R := by
    rw [Real.dist_eq,abs_lt]
    change b ∈ Ioo (a-R) (a+R) at hb
    constructor <;> linarith [hb.1,hb.2]
  have near : (b,z) ∈ Metric.ball (a,(0:Plane)) R := by
    rw [Metric.mem_ball,Prod.dist_eq,dist_zero_right]
    exact max_lt d hz
  obtain ⟨⟨l,r,G,lo,hl,hi,up,eq,cg,pg,cw,pw⟩,init,sol⟩ := h near
  exact ⟨init,fun t ht => (sol t ht).1,l,r,lo,hl,hi,up,
    periodic_bounce (hl.trans hi) eq cg pg cw pw⟩

/-- A conditional estimate for maps with the return primitive identities.
Existence of a nonzero-drift physical return is a separate obligation. -/
def PrimitiveHorizon (a : ℝ) : Prop :=
  ∀ (κ : ℝ) (F : ℝ × ℝ × Plane → Plane) (S : ℝ × ℝ × Plane → ℝ) (L : Plane → Plane →L[ℝ] ℝ),
    ReturnPrimitive g.energyAction a κ F S L → ReturnHorizon F a

end Flow

/-- The same field has a stable magnetic axis, a nondegenerate action
peak varying with energy, and periodic longitudinal mirror orbits. -/
theorem energy_band_construction :
    ∃ (θ s A B τ : ℝ), s ∈ Ioo (-θ) θ ∧ 0 < A ∧ 0 < B ∧ θ ∈ Ioo 0 π ∧
      300*π/11 ≤ |τ| ∧ ∃ (p : Poly) (k : ℝ), (k = 0 ∨ k = 1) ∧
      ∀ y : ℝ, ∃ b : Program, quartic θ s b = y ∧
      let q := p + Control.tail k b
      IsHarmonic q ∧ Seed.Fits q ∧ VacuumField domain (target q) ∧
      (∃ f : Flow q π, let a := 2-cos θ
        (∀ n : ℕ, ContDiffAt ℝ n f.energyAction (a,0)) ∧
        f.PeakBand a ∧ f.BounceBand a ∧ f.PrimitiveHorizon a) ∧
      Nonempty (Flow q (2*π)) ∧ ∀ F : Flow q (2*π),
        F.MagneticTwist A B τ ∧
        F.RotatingSections τ ∧ F.NestedSections ∧ F.StableAxis := by
  obtain ⟨θ,ht,s,hs,A,B,τ,hA,hB,_,_,_,hm,p,k,hk,sel⟩ := stable_quadratic_construction
  refine ⟨θ,s,A,B,τ,hs,hA,hB,ht,hm,p,k,hk,?_⟩
  intro y
  obtain ⟨b,hy,ih,iq,hv,⟨f,limits,_⟩,existsFlow,all⟩ := sel y
  have peak := f.peak_band ih iq ht limits
  have cj := f.energyAction_smooth ih iq ht
  refine ⟨b,hy,ih,iq,hv,⟨f,cj,peak,f.bounce_band ih iq ht,?_⟩,existsFlow,all⟩
  · intro κ F S L h
    exact peak.horizon (by simpa using cj 2) h

end PlasmaLean.Circular.Construction
