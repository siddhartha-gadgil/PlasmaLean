/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingSweepPeriodLift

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


def periodicMetric (m : MetricData) : ComplexMetric :=
  ⟨complexify m.a,complexify m.b,complexify m.c,complexify m.e⟩

theorem MetricLip.extend {W : Set ℝ} {S : Set Angles} {K : ℝ → ComplexMetric}
    {g : ℝ → MetricData} (lip : MetricLip W S K) (op : IsOpen S)
    (inc : MapsTo embedPoint box S)
    (ak : ∀ y ∈ W, ∀ z ∈ S, AnalyticMetric (K y) z)
    (reg : ∀ y ∈ W, ∀ a ∈ ({(g y).a,(g y).b,(g y).c,(g y).e} : Set Label),
      AnalyticOnNhd ℝ a univ ∧ (∀ u t, a (u+2*π,t) = a (u,t)) ∧ (∀ u t, a (u,t+2*π) = a (u,t)))
    (eq : ∀ y ∈ W, ∀ p ∈ box, AgreesMetric (K y) (g y) p) :
    ∃ s : ℝ, 0 < s ∧ MetricLip W (Newton.strip s) (periodicMetric ∘ g) ∧
      ∀ y ∈ W, (periodicMetric (g y)).Extends (g y) ∧ (periodicMetric (g y)).Periodic ∧
        ∀ z ∈ Newton.strip s, AnalyticMetric (periodicMetric (g y)) z := by
  obtain ⟨s,ps,sub⟩ := box_radius op inc
  have run (A : ℝ → Angular) (a : ℝ → Label) (b : SweepLip W S A)
      (an : ∀ y ∈ W, AnalyticOnNhd ℂ (A y) S)
      (m : ∀ y ∈ W, a y ∈ ({(g y).a,(g y).b,(g y).c,(g y).e} : Set Label))
      (e : ∀ y ∈ W, ∀ p ∈ box, A y (embedPoint p) = (a y p : ℂ)) :=
    b.extend ps sub an (fun y hy => (reg y hy _ (m y hy)).1)
      (fun y hy => (reg y hy _ (m y hy)).2.1) (fun y hy => (reg y hy _ (m y hy)).2.2) e
  obtain ⟨a,ha⟩ := run (fun y => (K y).a) (fun y => (g y).a) lip.1
    (fun y hy z hz => (ak y hy z hz).1) (by simp) (fun y hy p hp => (eq y hy p hp).1)
  obtain ⟨b,hb⟩ := run (fun y => (K y).b) (fun y => (g y).b) lip.2.1
    (fun y hy z hz => (ak y hy z hz).2.1) (by simp) (fun y hy p hp => (eq y hy p hp).2.1)
  obtain ⟨c,hc⟩ := run (fun y => (K y).c) (fun y => (g y).c) lip.2.2.1
    (fun y hy z hz => (ak y hy z hz).2.2.1) (by simp) (fun y hy p hp => (eq y hy p hp).2.2.1)
  obtain ⟨e,he⟩ := run (fun y => (K y).e) (fun y => (g y).e) lip.2.2.2
    (fun y hy z hz => (ak y hy z hz).2.2.2) (by simp) (fun y hy p hp => (eq y hy p hp).2.2.2)
  refine ⟨s,ps,⟨a,b,c,e⟩,?_⟩
  intro y hy
  obtain ⟨ra,pa,aa⟩ := ha y hy
  obtain ⟨rb,pb,ab⟩ := hb y hy
  obtain ⟨rc,pc,ac⟩ := hc y hy
  obtain ⟨re,pe,ae⟩ := he y hy
  refine ⟨fun p => ⟨ra p,rb p,rc p,re p⟩,⟨?_⟩,fun z hz => ⟨aa z hz,ab z hz,ac z hz,ae z hz⟩⟩
  intro F hf
  simp only [mem_insert_iff,mem_singleton_iff] at hf
  rcases hf with rfl|rfl|rfl|rfl
  · exact pa
  · exact pb
  · exact pc
  · exact pe

theorem MetricLip.extend_marked {W : Set ℝ} {S : Set Angles} {K : ℝ → ComplexMetric}
    {k : ℝ → Map3} (lip : MetricLip W S K) (op : IsOpen S)
    (inc : MapsTo embedPoint box S)
    (ak : ∀ y ∈ W, ∀ z ∈ S, AnalyticMetric (K y) z)
    (seed : ∀ y ∈ W, Nonempty (MarkedSeed (k y) (B ∘ k y) y β))
    (eq : ∀ y ∈ W, ∀ p ∈ box, AgreesMetric (K y) (induced (k y) (B ∘ k y)) p) :
    let g := fun y => induced (k y) (B ∘ k y)
    ∃ s : ℝ, 0 < s ∧ MetricLip W (Newton.strip s) (periodicMetric ∘ g) ∧
      ∀ y ∈ W, (periodicMetric (g y)).Extends (g y) ∧ (periodicMetric (g y)).Periodic ∧
        ∀ z ∈ Newton.strip s, AnalyticMetric (periodicMetric (g y)) z := by
  intro g
  apply lip.extend op inc ak _ eq
  intro y hy a ha
  obtain ⟨h⟩ := seed y hy
  have ab : AnalyticOnNhd ℝ (B ∘ k y) univ := h.gradient ▸ gradient_analytic h.ak h.af h.imm
  have per := induced_periodic (B := B ∘ k y) h.kx h.ku
    (fun x t => congrArg B (h.kx x t)) (fun x t => congrArg B (h.ku x t))
  exact ⟨induced_analytic h.ak ab h.imm a ha,per.1 a ha,per.2 a ha⟩

end Persist
end PlasmaLean.Circular.Construction.Flow
