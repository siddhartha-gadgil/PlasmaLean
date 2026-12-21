/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularSixLipschitz
public import PlasmaLean.Design.CircularSweepPeriods

/-! # Frequency dependence for the pressure branches of the circular construction -/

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

open RotationSeries

def StripFamily (T : Plane → Plane) (H : ℝ ≃o ℝ) (f : ℝ → ℝ) (Ω γ : ℝ) :=
    ∃ b D ε δ : ℝ, 0 < b ∧ 0 < D ∧ 0 < ε ∧ 0 < δ ∧
      let U := {ω : ℝ | |ω-Ω| < δ ∧ ω/(2*π) ∈ CoilControl.retained γ 6}
      ∃ (Y : ℝ → ℂ → Angles) (s : ℝ → ℝ),
        (∀ ω ∈ U, StripLift T H (f ∘ H) ω ε b (Y ω) ∧ (traceReal (Y ω) (s ω)).1 = 0) ∧
        ∀ ω ∈ U, ∀ ν ∈ U, ∀ z : ℂ, |z.im| < b →
          ‖Y ν (z+s ν) - Y ω (z+s ω)‖ ≤ D*|ν-ω|

def LipschitzBranch (d : SectionWitness F R z ι) (f : ℝ → ℝ) (ρ σ c : ℝ) (V : Set Space)
    (N : ℝ) :=
  PeriodBranch d f ρ σ c V N ∧
  ∀ (t x r b : ℝ) (a : WindingTrace (torusMap R z) (target p ∘ torusMap R z) t x r b),
    |x-ι| < 1/4 → 0 < r → ∀ W : Space → Space, VacuumField V W →
    (∀ m ∈ V, ‖W m - target p m‖ ≤ N ∧ ‖fderiv ℝ W m - fderiv ℝ (target p) m‖ ≤ N) →
    (∀ q, W (torusMap R z q) = a.X q) → ∃ L : ℝ ≃o ℝ,
      AnalyticOnNhd ℝ (fun u => L u) univ ∧ AnalyticOnNhd ℝ (fun u => L.symm u) univ ∧
      (∀ u, L (u+2*π) = L u + 2*π) ∧ (∀ u, deriv (fun y => L y) u ∈ Icc (1/4:ℝ) 3) ∧
      ∀ γ : ℝ, 0 < γ → StripFamily (lifted d (back W (2*π))) L f (offset d x) γ

theorem lipschitz_branch (d : SectionWitness F R z ι) {f : ℝ → ℝ} {ρ σ c N : ℝ}
    (af : AnalyticOnNhd ℝ f univ) (pf : Function.Periodic f (2*π))
    (pc : 0 < c) (pr : 0 < ρ)
    (ann : PeriodBranch d f ρ σ c V N) : LipschitzBranch d f ρ σ c V N := by
  refine ⟨ann,?_⟩
  intro t x r b a close pos W vac bd val
  obtain ⟨L,al,ai,deg,low,prep,hit⟩ := ann.1.1.1.1.2 t x r b a close pos W vac bd val
  obtain ⟨_,tw⟩ := ann.1.1.1.1.1.1.1.1 W vac bd
  refine ⟨L,al,ai,deg,low,fun _ pe => strip_lipschitz af pf al deg low pc pr
    (fun q hq => (tw q hq).2.2.2.1.differentiableAt)
    (fun q hq => (tw q hq).2.2.2.2) prep hit pe⟩

end Persist

end PlasmaLean.Circular.Construction.Flow
