/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingControlledSweepBound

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


variable {W : Set ℝ} {S : Set Angles} {s : ℝ}

theorem SweepBound.extend {M : ℝ} {K : ℝ → Angular} {h : ℝ → Label}
    (lip : SweepBound W S M K) (ps : 0 < s) (inc : ∀ p ∈ box, ball (embedPoint p) s ⊆ S)
    (ak : ∀ y ∈ W, AnalyticOnNhd ℂ (K y) S)
    (ah : ∀ y ∈ W, AnalyticOnNhd ℝ (h y) univ)
    (pa : ∀ y ∈ W, ∀ a t, h y (a+2*π,t) = h y (a,t))
    (pu : ∀ y ∈ W, ∀ a t, h y (a,t+2*π) = h y (a,t))
    (eq : ∀ y ∈ W, ∀ p ∈ box, K y (embedPoint p) = (h y p : ℂ)) :
    CoeffControl W s M (complexify ∘ h) ∧
      ∀ y ∈ W, (∀ p, complexify (h y) (embedPoint p) = (h y p : ℂ)) ∧
        (∀ a t, complexify (h y) (a+2*π,t) = complexify (h y) (a,t) ∧
          complexify (h y) (a,t+2*π) = complexify (h y) (a,t)) ∧
        AnalyticOnNhd ℂ (complexify (h y)) (Newton.strip s) := by
  have localEq {z : Angles} (hz : z ∈ Newton.strip s) :
      ∃ u : Plane, z-embedPoint u ∈ S ∧
        ∀ y ∈ W, complexify (h y) =ᶠ[𝓝 z] (fun w => K y (w-embedPoint u)) := by
    obtain ⟨u,p,m,inb,per⟩ := turn_box hz
    refine ⟨u,inc p m inb,?_⟩
    intro y hy
    have patch := box_patch (ah y hy) (ak y hy) (eq y hy) m ps (inc p m)
    have c : ContinuousAt (fun w : Angles => w-embedPoint u) z := by fun_prop
    filter_upwards [c.eventually (isOpen_ball.eventually_mem inb)] with w hw
    have e := complexify_period (per (h y) (pa y hy) (pu y hy)) (w-embedPoint u)
    rw [sub_add_cancel] at e
    exact e.trans (patch.agree hw)
  have an := (lip.lip.extend ps inc ak ah pa pu eq).2
  obtain ⟨_,bd,le⟩ := lip
  refine ⟨⟨?_,?_⟩,an⟩
  · intro y hy z hz
    obtain ⟨u,m,e⟩ := localEq hz
    rw [Function.comp_apply,(e y hy).self_of_nhds]
    exact bd y hy _ m
  · intro y hy v hv z hz
    obtain ⟨u,m,e⟩ := localEq hz
    rw [Function.comp_apply,Function.comp_apply,(e y hy).self_of_nhds,(e v hv).self_of_nhds]
    exact le y hy v hv _ m

theorem bounded_periodic {k : ℝ → Map3} {J : ℝ → Label} {K : ℝ → ComplexMetric}
    {P Q : ℝ → Angular} {M : ℝ}
    (ps : 0 < s) (inc : ∀ p ∈ box, ball (embedPoint p) s ⊆ S)
    (seed : ∀ y ∈ W, ∃ h : MarkedSeed (k y) (B ∘ k y) y β, J y = h.F)
    (ak : ∀ y ∈ W, ∀ z ∈ S, AnalyticMetric (K y) z ∧ AnalyticAt ℂ (P y) z ∧ AnalyticAt ℂ (Q y) z)
    (eq : ∀ y ∈ W, ∀ p ∈ box, AgreesMetric (K y) (induced (k y) (B ∘ k y)) p ∧
      P y (embedPoint p) = (fderiv ℝ (J y) p (1,0) : ℂ) ∧
      Q y (embedPoint p) = (fderiv ℝ (J y) p (0,1) : ℂ))
    (ba : SweepBound W S M (fun y => (K y).a)) (bb : SweepBound W S M (fun y => (K y).b))
    (bc : SweepBound W S M (fun y => (K y).c)) (be : SweepBound W S M (fun y => (K y).e))
    (bp : SweepBound W S M P) (bq : SweepBound W S M Q) :
    ControlledData W (fun y => induced (k y) (B ∘ k y)) J s M := by
  let g := fun y => induced (k y) (B ∘ k y)
  have reg (y) (hy : y ∈ W) (a) (ha : a ∈ ({(g y).a,(g y).b,(g y).c,(g y).e} : Set Label)) :
      AnalyticOnNhd ℝ a univ ∧ (∀ u t, a (u+2*π,t) = a (u,t)) ∧ (∀ u t, a (u,t+2*π) = a (u,t)) := by
    obtain ⟨h,_⟩ := seed y hy
    have ab : AnalyticOnNhd ℝ (B ∘ k y) univ := h.gradient ▸ gradient_analytic h.ak h.af h.imm
    have per := induced_periodic (B := B ∘ k y) h.kx h.ku
      (fun x t => congrArg B (h.kx x t)) (fun x t => congrArg B (h.ku x t))
    exact ⟨induced_analytic h.ak ab h.imm a ha,per.1 a ha,per.2 a ha⟩
  have run (A : ℝ → Angular) (a : ℝ → Label) (b : SweepBound W S M A)
      (an : ∀ y ∈ W, AnalyticOnNhd ℂ (A y) S)
      (m : ∀ y ∈ W, a y ∈ ({(g y).a,(g y).b,(g y).c,(g y).e} : Set Label))
      (e : ∀ y ∈ W, ∀ p ∈ box, A y (embedPoint p) = (a y p : ℂ)) :=
    b.extend ps inc an (fun y hy => (reg y hy _ (m y hy)).1)
      (fun y hy => (reg y hy _ (m y hy)).2.1) (fun y hy => (reg y hy _ (m y hy)).2.2) e
  obtain ⟨a,ha⟩ := run (fun y => (K y).a) (fun y => (g y).a) ba
    (fun y hy z hz => (ak y hy z hz).1.1) (by simp) (fun y hy p hp => (eq y hy p hp).1.1)
  obtain ⟨b,hb⟩ := run (fun y => (K y).b) (fun y => (g y).b) bb
    (fun y hy z hz => (ak y hy z hz).1.2.1) (by simp) (fun y hy p hp => (eq y hy p hp).1.2.1)
  obtain ⟨c,hc⟩ := run (fun y => (K y).c) (fun y => (g y).c) bc
    (fun y hy z hz => (ak y hy z hz).1.2.2.1) (by simp) (fun y hy p hp => (eq y hy p hp).1.2.2.1)
  obtain ⟨e,he⟩ := run (fun y => (K y).e) (fun y => (g y).e) be
    (fun y hy z hz => (ak y hy z hz).1.2.2.2) (by simp) (fun y hy p hp => (eq y hy p hp).1.2.2.2)
  have cp (v : Plane) (y) (hy : y ∈ W) :
      AnalyticOnNhd ℝ (angularComponent (J y) v) univ ∧
      (∀ u t, angularComponent (J y) v (u+2*π,t) = angularComponent (J y) v (u,t)) ∧
      (∀ u t, angularComponent (J y) v (u,t+2*π) = angularComponent (J y) v (u,t)) := by
    obtain ⟨h,ej⟩ := seed y hy
    rw [ej]
    exact component_regular h v
  obtain ⟨p,hp⟩ := bp.extend (h := fun y => angularComponent (J y) (1,0)) ps inc
    (fun y hy z hz => (ak y hy z hz).2.1) (fun y hy => (cp _ y hy).1)
    (fun y hy => (cp _ y hy).2.1) (fun y hy => (cp _ y hy).2.2) (fun y hy z hz => (eq y hy z hz).2.1)
  obtain ⟨q,hq⟩ := bq.extend (h := fun y => angularComponent (J y) (0,1)) ps inc
    (fun y hy z hz => (ak y hy z hz).2.2) (fun y hy => (cp _ y hy).1)
    (fun y hy => (cp _ y hy).2.1) (fun y hy => (cp _ y hy).2.2) (fun y hy z hz => (eq y hy z hz).2.2)
  have nn := ba.1
  refine ⟨⟨⟨⟨M,nn,a⟩,⟨M,nn,b⟩,⟨M,nn,c⟩,⟨M,nn,e⟩⟩,⟨M,nn,p⟩,⟨M,nn,q⟩,?_⟩,a,b,c,e,p,q⟩
  intro y hy
  obtain ⟨ra,pa,aa⟩ := ha y hy
  obtain ⟨rb,pb,ab⟩ := hb y hy
  obtain ⟨rc,pc,ac⟩ := hc y hy
  obtain ⟨re,pe,ae⟩ := he y hy
  obtain ⟨rp,pp,ap⟩ := hp y hy
  obtain ⟨rq,pq,aq⟩ := hq y hy
  refine ⟨fun z => ⟨ra z,rb z,rc z,re z⟩,⟨?_⟩,⟨rp,rq⟩,?_,
    fun z hz => ⟨⟨aa z hz,ab z hz,ac z hz,ae z hz⟩,ap z hz,aq z hz⟩⟩
  · intro F hf
    simp only [mem_insert_iff,mem_singleton_iff] at hf
    rcases hf with rfl|rfl|rfl|rfl
    · exact pa
    · exact pb
    · exact pc
    exact pe
  intro F hf
  simp only [mem_insert_iff,mem_singleton_iff] at hf
  rcases hf with rfl|rfl
  · exact pp
  exact pq

end Persist
end PlasmaLean.Circular.Construction.Flow
