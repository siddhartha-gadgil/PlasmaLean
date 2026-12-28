/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingMetricBudget
public import PlasmaLean.Design.CircularMovingGraphRelSpatialStabilityPeakPressure

/-! # Retaining the real metric bounds through the analytic comparison -/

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

open MetricData.RealBounds

open MetricSheet


def MeasuredAnalyticWindow (K : ℝ → Map3) (G : Space → Space) (d : Settings)
    (t a b β s r R m M A B J u ρ B₀ : ℝ) :=
  let D := √t
  ∃ (δ : ℝ) (S : ℝ → MetricSheet t m M β),
    0 < δ ∧ δ ≤ u^2 ∧ δ ≤ 1/2 ∧ (S a).r ≤ s ∧
    (∀ x ∈ threeWindow d.γ δ a, (S x).g = induced (K x) (G ∘ K x) ∧
      (S x).g.RealBounds (S x).F ρ B₀) ∧
    (∀ x ∈ threeWindow d.γ δ a, (S x).g.ShiftMargin t d.r (S x).r (S x).F) ∧
    ∀ x ∈ threeWindow d.γ δ a, ∀ y ∈ threeWindow d.γ δ a, y < x →
      ∃ Q : ℝ, 0 < Q ∧ r ≤ 1/Q ∧ 1/Q ≤ R ∧
      ∀ {σ U V : ℝ} (run : Schedule d.s σ (7*D) U V d.r),
        ∃ h : (S y).Comparison (S x) (d.plan run) x y D A B J Q,
          ∀ f ∈ threeWindow d.γ δ b, h.pair.setup.Tube f

def MeasuredMetricWindow (K : ℝ → Map3) (G : Space → Space) (η γ t a b β s C r u ρ B m M : ℝ) :=
  let D := √t
  ∃ (δ N : ℝ) (S : ℝ → MetricSheet t m M β),
    8192 * threeRatio D C r N (1/2) 2 m M * γ ≤ min η 1 ∧
    0 < δ ∧ δ ≤ u^2 ∧ (S a).r ≤ s ∧ 0 < m ∧ 0 < M ∧
    (∀ x ∈ threeWindow γ δ a, (S x).g = induced (K x) (G ∘ K x) ∧
      (S x).g.RealBounds (S x).F ρ B) ∧
    (∀ f ∈ threeWindow γ δ b, ∀ x ∈ threeWindow γ δ a, ∀ y ∈ threeWindow γ δ a,
      y < x → (S y).QuadraticPair (S x) D C r N f x y)

theorem measured_uniform_window {μ L : ℝ} (N : ℝ) (pμ : 0 < μ) (pL : 1 ≤ L) :
    ∃ A : ℝ, 0 < A ∧ ∀ (K : ℝ → Map3) (G : Space → Space) (d : Settings)
      {t a b β s u ρ B r : ℝ}, d.ρ = 4 → d.r ≤ radius ρ B →
      0 < ρ → 0 < B → r ∈ Ioc (0:ℝ) (ρ/2) → t ∈ Ioc (0:ℝ) 1 →
      a ∈ retained d.γ 3 → UniformWindow K G d t a b β s u ρ B r N μ L →
      MeasuredAnalyticWindow K G d t a b β s (1/upper B r) (1/lower ρ B)
        (lower ρ B) (upper B r) A A A u ρ B := by
  obtain ⟨A,pa,make⟩ := MetricSheet.compact_comparison (MetricSheet.Packet.compact N μ)
    (MetricSheet.Packet.region_valid pμ) pL
  refine ⟨A,pa,?_⟩
  intro K G d t a b β s u ρ B r eq cap pρ pB hr ht ha win
  obtain ⟨δ,S,pδ,sm,tiny,le,info,pair⟩ := win
  have ma : a ∈ threeWindow d.γ δ a := ⟨ha,by simp [pδ.le]⟩
  refine ⟨δ,S,pδ,sm,tiny,(info a ma).2.1.le.trans le,fun x hx => ⟨(info x hx).1,(info x hx).2.2.1⟩,?_,?_⟩
  · intro x hx
    obtain ⟨_,e,g,_⟩ := info x hx
    exact g.shift_small pρ pB ht.1.le (by rwa [e]) cap
  intro x hx y hy lt
  obtain ⟨_,_,_,rx,kx⟩ := info x hx
  obtain ⟨_,e,g,ry,ky⟩ := info y hy
  obtain ⟨Q,avg,lo,hi,cont⟩ := (S y).average g pρ pB ⟨ht.1.le,ht.2⟩
    (by rw [e]; linarith [hr.2])
  rw [e] at hi
  have pm : 0 < lower ρ B := by unfold lower; positivity
  have pq := pm.trans_le lo
  refine ⟨Q,pq,one_div_le_one_div_of_le pq hi,one_div_le_one_div_of_le pm lo,?_⟩
  intro σ U V run
  obtain ⟨lip,tube⟩ := pair x hx y hy lt
  have h := make (q := d.plan run) eq lt (Real.sqrt_pos.2 ht.1)
    (Real.sqrt_le_one.mpr ht.2) (by rw [abs_of_pos ht.1,Real.sq_sqrt ht.1.le])
    ry rx cont avg (fun v hv => ⟨ky v hv,kx v hv,lip v hv⟩)
  exact ⟨h,tube run h⟩

end PlasmaLean.Circular.Construction.Flow
