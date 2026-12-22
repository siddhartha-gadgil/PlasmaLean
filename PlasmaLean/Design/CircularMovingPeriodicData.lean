/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingComponent
public import PlasmaLean.Design.CircularMovingTravelChart

/-! # The angular components of the field one-form on the complex sweep -/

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

def periodicComponent (J : ℝ → Label) (v : Plane) (y : ℝ) :=
  complexify (angularComponent (J y) v)

def PeriodicData (W : Set ℝ) (g : ℝ → MetricData) (J : ℝ → Label) (s : ℝ) :=
  let m := periodicMetric ∘ g
  let P := periodicComponent J (1,0)
  let Q := periodicComponent J (0,1)
  MetricLip W (Newton.strip s) m ∧ SweepLip W (Newton.strip s) P ∧
  SweepLip W (Newton.strip s) Q ∧
  ∀ y ∈ W, (m y).Extends (g y) ∧ (m y).Periodic ∧
    ComplexMetric.LiftPotential (P y) (Q y) (J y) ∧
    (∀ H ∈ ({P y,Q y} : Set Angular), ∀ a t, H (a+2*π,t) = H (a,t) ∧
      H (a,t+2*π) = H (a,t)) ∧
    ∀ z ∈ Newton.strip s, AnalyticMetric (m y) z ∧ AnalyticAt ℂ (P y) z ∧ AnalyticAt ℂ (Q y) z

theorem periodic_data {K : ℝ → ComplexMetric} {k : ℝ → Map3} {J : ℝ → Label}
    (lip : MetricLip W S K) (op : IsOpen S) (inc : MapsTo embedPoint box S)
    (ak : ∀ y ∈ W, ∀ z ∈ S, AnalyticMetric (K y) z)
    (seed : ∀ y ∈ W, ∃ h : MarkedSeed (k y) (B ∘ k y) y β, J y = h.F)
    (eq : ∀ y ∈ W, ∀ p ∈ box, AgreesMetric (K y) (induced (k y) (B ∘ k y)) p)
    (localData : ∀ v : Plane, ∃ L : ℝ → Angular, SweepLip W S L ∧
      (∀ y ∈ W, AnalyticOnNhd ℂ (L y) S) ∧
      ∀ y ∈ W, ∀ p ∈ box, L y (embedPoint p) = (fderiv ℝ (J y) p v : ℂ)) :
    ∃ s : ℝ, 0 < s ∧ PeriodicData W (fun y => induced (k y) (B ∘ k y)) J s := by
  have mk : ∀ y ∈ W, Nonempty (MarkedSeed (k y) (B ∘ k y) y β) :=
    fun y hy => ⟨(seed y hy).choose⟩
  obtain ⟨s,ps,⟨a,b,c,e⟩,ok⟩ := lip.extend_marked op inc ak mk eq
  obtain ⟨r,pr,sub⟩ := box_radius op inc
  have pt := lt_min ps pr
  have down : Newton.strip (min s r) ⊆ Newton.strip s :=
    fun _ h => ⟨h.1.trans_le (min_le_left _ _),h.2.trans_le (min_le_left _ _)⟩
  have patch (p) (hp : p ∈ box) : ball (embedPoint p) (min s r) ⊆ S :=
    (ball_subset_ball (min_le_right _ _)).trans (sub p hp)
  obtain ⟨P,lp,ap,ep⟩ := localData (1,0)
  obtain ⟨Q,lq,aq,eq'⟩ := localData (0,1)
  obtain ⟨p,dp⟩ := extend_component (1,0) seed lp ap ep pt patch
  obtain ⟨q,dq⟩ := extend_component (0,1) seed lq aq eq' pt patch
  refine ⟨_,pt,⟨a.mono down,b.mono down,c.mono down,e.mono down⟩,p,q,?_⟩
  intro y hy
  obtain ⟨ex,per,an⟩ := ok y hy
  obtain ⟨px,pp,hp⟩ := dp y hy
  obtain ⟨qx,qp,hq⟩ := dq y hy
  refine ⟨ex,per,⟨px,qx⟩,?_,fun z hz => ⟨an z (down hz),hp z hz,hq z hz⟩⟩
  intro H hH
  simp only [mem_insert_iff,mem_singleton_iff] at hH
  rcases hH with rfl|rfl
  · exact pp
  exact qp

end Persist
end PlasmaLean.Circular.Construction.Flow
