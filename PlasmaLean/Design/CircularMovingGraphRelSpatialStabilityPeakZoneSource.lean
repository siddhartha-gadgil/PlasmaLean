/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphRelSpatialStabilityPeakZoneOutlet

/-! # Uniform source ceilings for the whole family -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel

open MeasureTheory Set PlasmaLean.Contract
open scoped NNReal

open Fields Real
open scoped RealInnerProductSpace

namespace Kernel

open Filter Topology Metric
open scoped ContDiff

namespace Local

namespace Reaction

open Flight.Species
open scoped ENNReal

variable {c A N : ℝ}

def CommonNet (p₀ : 0 ≤ A) (N : ℝ) :=
  ∀ {c : ℝ} (h : c ∈ Icc (52000:ℝ) 52002),
    let P := commonParameters h p₀
    ∀ {r : ℝ≥0∞} {u : Fiber r}, (∀ᵐ z ∂Flight.Species.μ, 0 ≤ u z) →
    ∀ᵐ z ∂Flight.Species.μ, net P u z ∈ Icc (-(P.loss * u z)) N

theorem common_net (p₀ : 0 ≤ A) : ∃ N : ℝ, 0 ≤ N ∧ CommonNet p₀ N := by
  obtain ⟨A,a,v⟩ := outlet_alpha.common_box p₀
  obtain ⟨B,b,w⟩ := outlet_neutron.common_box p₀
  refine ⟨max A B,a.trans (le_max_left _ _),?_⟩
  intro c hc P r u h
  obtain ⟨d,t⟩ := losses P h
  apply all_species_ae
  intro i
  filter_upwards [species_ae h i,d,t,v hc u,w hc u] with x p d₁ t₁ v₁ w₁
  have q := neg_nonpos.mpr (mul_nonneg P.nonneg.2.2.1 p)
  have n := a.trans (le_max_left A B)
  obtain ⟨e₀,e₁,e₂,e₃,e₄,e₅⟩ := net_slots P u x
  fin_cases i
  · change net P u (0,x) ∈ Icc _ _
    rw [e₀]
    exact ⟨neg_le_neg d₁.2,(neg_nonpos.mpr d₁.1).trans n⟩
  · change net P u (1,x) ∈ Icc _ _
    rw [e₁]
    exact ⟨neg_le_neg t₁.2,(neg_nonpos.mpr t₁.1).trans n⟩
  · change net P u (2,x) ∈ Icc _ _
    rw [e₂]
    exact ⟨q,n⟩
  · change net P u (3,x) ∈ Icc _ _
    rw [e₃]
    exact ⟨q,n⟩
  · change net P u (4,x) ∈ Icc _ _
    rw [e₄]
    exact ⟨q.trans v₁.1,v₁.2.trans (le_max_left _ _)⟩
  · change net P u (5,x) ∈ Icc _ _
    rw [e₅]
    exact ⟨q.trans w₁.1,w₁.2.trans (le_max_right _ _)⟩

theorem CommonNet.shifted_box {p₀ : 0 ≤ A} (v : CommonNet p₀ N) (n : 0 ≤ N)
    (hc : c ∈ Icc (52000:ℝ) 52002) :
    let P := commonParameters hc p₀
    ∀ {r : ℝ≥0∞} [Fact (1 ≤ r)] (hr : r = 1 ∨ r = 2) (a : Activation r)
      {ρ : ℝ}, P.loss ≤ ρ → ∀ (t : ℝ) {M : ℝ} {u : Fiber r},
        Mild.Box M u → Mild.Box (ρ*M+N) (shifted P hr a ρ t u) := by
  intro P r _ hr a ρ h t M u b
  have j := a.bound t u
  have d := P.nonneg.2.2.1.trans h
  have g := v hc (u := u) (Eventually.mono b (fun _ f => f.1))
  filter_upwards [b,g,shifted_ae P hr a ρ t u] with z f l e
  rw [e]
  constructor
  · have w := mul_le_mul_of_nonneg_left l.1 j.1
    rw [mul_neg] at w
    have y := (mul_le_of_le_one_left (mul_nonneg P.nonneg.2.2.1 f.1) j.2).trans
      (mul_le_mul_of_nonneg_right h f.1)
    exact neg_le_iff_add_nonneg'.mp ((neg_le_neg y).trans w)
  · exact add_le_add (mul_le_mul_of_nonneg_left f.2 d)
      ((mul_le_mul_of_nonneg_left l.2 j.1).trans (mul_le_of_le_one_left n j.2))

end Reaction

end Local

end Kernel

end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel
