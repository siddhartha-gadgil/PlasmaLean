/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingControlledSweepNear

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


theorem sweep_achieved {h M ρ C r : ℝ} (ph : 0 < h) (pm : 0 ≤ M)
    (pρ : 0 < ρ) (pc : 0 < C) (pr : 0 < r) :
    ∃ N μ s : ℝ, 1 ≤ N ∧ 0 < μ ∧ 0 < s ∧
    ∀ {γ α x t u d : ℝ} {U : Set Angles} {A Y : ℝ → Angles → Vector3}
      {k : ℝ → Map3} {B : Space → Space} {J : ℝ → Label} {β : ℝ},
    let W := threeWindow γ α x
    x ∈ retained γ 3 → 0 < α → 0 < u → r ≤ d → t ∈ Icc (0:ℝ) 1 →
    (∀ p ∈ box, ball (embedPoint p) h ⊆ U) →
    SweepBound W U M A → SweepBound W U M Y →
    (∀ y ∈ W, AnalyticOnNhd ℂ (A y) U) → (∀ y ∈ W, AnalyticOnNhd ℂ (Y y) U) →
    (∀ y ∈ W, ∃ a : MarkedSeed (k y) (B ∘ k y) y β, J y = a.F) →
    (∀ y ∈ W, ∀ p ∈ box, ∀ᶠ q in 𝓝 p, A y (embedPoint q) = liftVector (k y q)) →
    (∀ y ∈ W, ∀ p ∈ box, Y y (embedPoint p) = liftVector (B (k y p))) →
    (induced (k x) (B ∘ k x)).RealBounds (J x) (2*ρ) (C/2) →
    AchievedWindow k B γ x t β u d ρ C r N μ N s := by
  obtain ⟨l,N,pl,pn,get⟩ := controlled_sweep_near ph pm (half_pos pc)
  obtain ⟨s,μ,ps,_,pμ,run⟩ := controlled_achieved pl pρ pc pr pn
  refine ⟨N,μ,s,pn,pμ,ps,?_⟩
  intro γ α x t u d U A Y k B J β W freq pa pu rd ht inc a b aa ab seed ea eb bd
  obtain ⟨δ,pδ,lim,hδ⟩ := get freq pa inc a b aa ab seed ea eb (fun p _ => (bd.determinant p).2)
  exact run freq pδ pu rd ht (fun y hy => seed y ⟨hy.1,le_trans hy.2 lim⟩) hδ bd

end Persist
end PlasmaLean.Circular.Construction.Flow
