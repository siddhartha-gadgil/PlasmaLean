/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingControlledNear

/-! # A fixed range of real and complex metric coefficients -/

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

/-- Every constant in the conclusion except the frequency neighborhood is fixed
before choosing the central seed and the frequency family. -/
theorem controlled_achieved {ρ B r l N : ℝ} (pl : 0 < l) (pρ : 0 < ρ) (pB : 0 < B)
    (pr : 0 < r) (pn : 1 ≤ N) :
    ∃ s μ : ℝ, 0 < s ∧ s ≤ l ∧ 0 < μ ∧
    ∀ {K : ℝ → Map3} {G : Space → Space} {γ x t β u d α : ℝ} {J : ℝ → Label},
      x ∈ retained γ 3 → 0 < α → 0 < u → r ≤ d → t ∈ Icc (0:ℝ) 1 →
      (∀ i ∈ threeWindow γ α x, ∃ h : MarkedSeed (K i) (G ∘ K i) i β, J i = h.F) →
      ControlledData (threeWindow γ α x) (fun i => induced (K i) (G ∘ K i)) J l N →
      (induced (K x) (G ∘ K x)).RealBounds (J x) (2*ρ) (B/2) →
      AchievedWindow K G γ x t β u d ρ B r N μ N s := by
  obtain ⟨s,μ,ps,sl,pm,run⟩ := controlled_window pl pρ pB pr pn
  refine ⟨s,μ,ps,sl,pm,?_⟩
  intro K G γ x t β u d α J hx pa pu rd ht mark data central
  have ma : x ∈ threeWindow γ α x := ⟨hx,by simp [pa.le]⟩
  obtain ⟨seed,e⟩ := mark x ma
  obtain ⟨ε,pe,real⟩ := Metric.eventually_nhds_iff.mp
    (data.1.controlled_near pl ma seed rfl e pρ pB central)
  let δ := min α (min (ε/2) (min (u^2) (1/2)))
  have pos : 0 < δ := by unfold δ; positivity
  have lim : δ ≤ α ∧ δ ≤ ε/2 ∧ δ ≤ u^2 ∧ δ ≤ 1/2 := by
    simp only [← le_min_iff]
    exact le_rfl
  have sub : threeWindow γ δ x ⊆ threeWindow γ α x :=
    fun _ h => ⟨h.1,le_trans h.2 lim.1⟩
  refine ⟨rd,δ,pos,lim.2.2.1,lim.2.2.2,
    run ⟨x,hx,by simp [pos.le]⟩ ht (fun i hi => mark i (sub hi)) (data.restrict sub) ?_⟩
  intro y hy
  apply real _ (sub hy)
  rw [Real.dist_eq]
  exact lt_of_le_of_lt hy.2 (lt_of_le_of_lt lim.2.1 (half_lt_self pe))

end PlasmaLean.Circular.Construction.Flow
