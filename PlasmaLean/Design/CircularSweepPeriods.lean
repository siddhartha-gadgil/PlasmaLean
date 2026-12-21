/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularSweepCirculation

/-! # Poloidal periods on both displaced branches -/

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

variable {p : Poly} {F : Flow p (2*π)} {R z : ℝ → ℝ → ℝ} {ι : ℝ}
  {B : Plane → Space} {t x r b : ℝ} {g : Plane → ℝ} {V : Set Space} {W : Space → Space}

def PeriodFlanks (d : SectionWitness F R z ι) (V : Set Space) (B : Space → Space) (f : ℝ → ℝ) (H : ℝ ≃o ℝ)
    (Ω σ r : ℝ) :=
  ∃ γ D : ℝ, 0 < γ ∧ 0 < D ∧
    (∃ᶠ ω in 𝓝[>] Ω, ω/(2*π) ∈ CoilControl.retained γ 6) ∧
    (∃ᶠ ω in 𝓝[<] Ω, ω/(2*π) ∈ CoilControl.retained γ 6) ∧
    ∀ᶠ ω : ℝ in 𝓝 Ω, ω ≠ Ω → ω/(2*π) ∈ CoilControl.retained γ 6 →
      ∃ Z, LiftCurve (lifted d (back B (2*π))) H (f ∘ H) ω (D*|ω-Ω|) Z ∧
        (∀ t, Z t ∈ band f r ∧ 0 < σ*(ω-Ω)*((Z t).2-f (Z t).1)) ∧
        SamePeriod B R z (d.chart.C ∘ Z) ω d.k ∧
        SweptTorus V B (d.chart.C ∘ Z) ω d.k ∧
        Disjoint (sweepRange B (d.chart.C ∘ Z) ω d.k) (range (torusMap R z))

def PeriodBranch (d : SectionWitness F R z ι) (f : ℝ → ℝ) (ρ σ c : ℝ) (V : Set Space)
    (N : ℝ) :=
  SweptBranch d f ρ σ c V N ∧
  ∀ (t x r b : ℝ) (a : WindingTrace (torusMap R z) (target p ∘ torusMap R z) t x r b),
    |x-ι| < 1/4 → 0 < r → ∀ W : Space → Space, VacuumField V W →
    (∀ m ∈ V, ‖W m - target p m‖ ≤ N ∧ ‖fderiv ℝ W m - fderiv ℝ (target p) m‖ ≤ N) →
    (∀ q, W (torusMap R z q) = a.X q) → ∃ L : ℝ ≃o ℝ,
      AnalyticOnNhd ℝ (fun u => L u) univ ∧ AnalyticOnNhd ℝ (fun u => L.symm u) univ ∧
      (∀ u, L (u+2*π) = L u + 2*π) ∧ (∀ u, deriv (fun y => L y) u ∈ Icc (1/4:ℝ) 3) ∧
      ∀ η : ℝ, 0 < η → η ≤ 1 → offset d x/(2*π) ∈ CoilControl.retained η 3 →
        PeriodFlanks d V W f L (offset d x) σ ρ

theorem period_branch (d : SectionWitness F R z ι) {f : ℝ → ℝ} {ρ σ c N : ℝ}
    (inside : ∀ u, d.Z u ∈ F.LaunchDomain)
    (h : IrrationalTorus p R z ι) (ak : AnalyticOnNhd ℝ (torusMap R z) univ)
    (af : AnalyticOnNhd ℝ f univ) (pf : Function.Periodic f (2*π))
    (eq : range (fun x => d.chart.C (x,f x)) = range d.Z)
    (pr : 0 < ρ) (sub : band f ρ ⊆ strip d) (cov : range (torusMap R z) ⊆ V)
    (ann : SweptBranch d f ρ σ c V N) : PeriodBranch d f ρ σ c V N := by
  refine ⟨ann,?_⟩
  intro t x r b a close pos W vac bd val
  obtain ⟨L,al,ai,deg,low,fl⟩ := ann.2 t x r b a close pos W vac bd val
  obtain ⟨_,tw⟩ := ann.1.1.1.1.1.1.1 W vac bd
  refine ⟨L,al,ai,deg,low,?_⟩
  intro η pe le hf
  obtain ⟨γ,D,pg,pd,right,left,get⟩ := fl η pe le hf
  refine ⟨γ,D,pg,pd,right,left,?_⟩
  filter_upwards [get] with ω go
  intro ne freq
  obtain ⟨Z,l,ord,tor,apart⟩ := go ne freq
  exact ⟨Z,l,ord,sweep_period d inside h ak af pf eq pr sub vac cov tw l.1 l.2.1
    (fun t => (ord t).1) tor,tor,apart⟩

end Persist

end PlasmaLean.Circular.Construction.Flow
