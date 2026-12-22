/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingSweepPeriod

/-! # Periodic continuation from a compact angular box -/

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

theorem SweepLip.extend {K : ℝ → Angular} {h : ℝ → Label}
    (lip : SweepLip W S K) (ps : 0 < s) (inc : ∀ p ∈ box, ball (embedPoint p) s ⊆ S)
    (ak : ∀ y ∈ W, AnalyticOnNhd ℂ (K y) S)
    (ah : ∀ y ∈ W, AnalyticOnNhd ℝ (h y) univ)
    (pa : ∀ y ∈ W, ∀ a t, h y (a+2*π,t) = h y (a,t))
    (pu : ∀ y ∈ W, ∀ a t, h y (a,t+2*π) = h y (a,t))
    (eq : ∀ y ∈ W, ∀ p ∈ box, K y (embedPoint p) = (h y p : ℂ)) :
    SweepLip W (Newton.strip s) (complexify ∘ h) ∧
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
  obtain ⟨M,pm,bd,le⟩ := lip
  refine ⟨⟨M,pm,?_,?_⟩,?_⟩
  · intro y hy z hz
    obtain ⟨u,m,e⟩ := localEq hz
    rw [Function.comp_apply,(e y hy).self_of_nhds]
    exact bd y hy _ m
  · intro y hy v hv z hz
    obtain ⟨u,m,e⟩ := localEq hz
    rw [Function.comp_apply,Function.comp_apply,(e y hy).self_of_nhds,(e v hv).self_of_nhds]
    exact le y hy v hv _ m
  intro y hy
  refine ⟨?_,?_,?_⟩
  · intro p
    obtain ⟨r,pr,F,pch⟩ := local_patch (ah y hy p trivial)
    exact (pch.agree (mem_ball_self pr)).trans (pch.eq _ (mem_ball_self pr))
  · intro a t
    have h₁ : ∀ q, h y (q+((2*π,0) : Plane)) = h y q := fun ⟨i,j⟩ => by simpa using pa y hy i j
    have h₂ : ∀ q, h y (q+((0,2*π) : Plane)) = h y q := fun ⟨i,j⟩ => by simpa using pu y hy i j
    simpa [embedPoint] using And.intro (complexify_period h₁ (a,t)) (complexify_period h₂ (a,t))
  · intro z hz
    obtain ⟨u,m,e⟩ := localEq hz
    have an : AnalyticAt ℂ (fun w : Angles => K y (w-embedPoint u)) z :=
      (ak y hy _ m).comp (x := z) (f := fun w => w-embedPoint u) (analyticAt_id.sub analyticAt_const)
    exact an.congr (e y hy).symm

end Persist
end PlasmaLean.Circular.Construction.Flow
