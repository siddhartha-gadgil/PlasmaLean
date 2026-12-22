/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingActual
public import PlasmaLean.Design.CircularMovingTune

/-! # Analytic inputs on a fixed strip for physical shells -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow
open Set Filter Topology Fields MeasureTheory Real
open scoped Interval
open PolynomialField Vacuum Design.RationalStellarator Real Rotation
open Harmonic Axis Control Forms Contract CircleEquation
open PlasmaLean.Circular.CoilControl.Newton

open PhaseData Stress Metric Persist

open CoilControl

def AnalyticWindow (K : ℝ → Map3) (G : Space → Space) (d : Settings)
    (t a b β s r R m M A B J u : ℝ) :=
  let D := √t
  ∃ (δ : ℝ) (S : ℝ → MetricSheet t m M β),
    0 < δ ∧ δ ≤ u^2 ∧ δ ≤ 1/2 ∧ (S a).r ≤ s ∧
    (∀ x ∈ threeWindow d.γ δ a, (S x).g = induced (K x) (G ∘ K x)) ∧
    (∀ x ∈ threeWindow d.γ δ a, (S x).g.ShiftMargin t d.r (S x).r (S x).F) ∧
    ∀ x ∈ threeWindow d.γ δ a, ∀ y ∈ threeWindow d.γ δ a, y < x →
      ∃ Q : ℝ, 0 < Q ∧ r ≤ 1/Q ∧ 1/Q ≤ R ∧
      ∀ {σ U V : ℝ} (run : Schedule d.s σ (7*D) U V d.r),
        ∃ h : (S y).Comparison (S x) (d.plan run) x y D A B J Q,
          ∀ f ∈ threeWindow d.γ δ b, h.pair.setup.Tube f

theorem tune_window (d : Settings) (κ A B J R : ℝ) {m M : ℝ}
    (pm : 0 < m) (pM : 0 < M) (pj : 0 ≤ J) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ D : ℝ in 𝓝[>] 0,
      ∀ (K : ℝ → Map3) (G : Space → Space) (η t a b β s r u : ℝ),
      D = √t → |b-κ| < 1/4 →
      8192 * threeRatio D C r R (1/2) 2 m M * d.γ ≤ min η 1 →
      AnalyticWindow K G d t a b β s r R m M A B J u →
      MetricWindow K G η d.γ t a b β s C r u := by
  obtain ⟨σ,U,V,C,_,_,_,pc,ev⟩ := d.tune_moving κ A B J R pm pj
  refine ⟨C,pc,?_⟩
  filter_upwards [ev] with D good
  intro K G η t a b β s r u eq near ratio win
  subst D
  obtain ⟨run,budget⟩ := good
  obtain ⟨δ,S,pδ,sm,cap,le,fit,margin,data⟩ := win
  refine ⟨δ,R,m,M,S,ratio,pδ,sm,le,pm,pM,fit,?_⟩
  intro f hf x hx y hy lt
  obtain ⟨Q,pq,lo,hi,get⟩ := data x hx y hy lt
  obtain ⟨h,tube⟩ := get run
  have dist : |f-b| ≤ δ := hf.2
  have close : |f-κ| ≤ 1 := by
    linarith [abs_sub_le f b κ]
  obtain ⟨w,cost⟩ := budget f ⟨hf.1,close⟩
  exact (cost Q hi).quadratic h pq lo hi (tube f hf) (margin y hy) (margin x hx)

end PlasmaLean.Circular.Construction.Flow
