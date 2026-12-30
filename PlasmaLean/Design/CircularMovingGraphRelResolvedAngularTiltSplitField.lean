/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphRelResolvedAngularBoxTailField
public import PlasmaLean.Design.CircularMovingGraphRelResolvedAngularTiltSplitDriven

/-! # Uniform field estimates with no upper angular rate cutoff -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Pulse

open Fields MeasureTheory Set Filter Topology Metric Flight Flight.Species MaxwellGroup
open Average (Spacetime)
open Rel.Transfer Rel.Kernel.Local.Reaction
open PlasmaLean.Circular.Construction.Flow.Persist.Burn
open scoped NNReal ENNReal

namespace Retarded

open MaxwellGroup.Kirchhoff
open Average (V V_smooth)
open scoped RealInnerProductSpace ContDiff

namespace Tail


variable {m : Fin 6 → ℝ} {rate : Fin 6 → ℝ → ℝ} {A : ℝ}

/-- Choose the bound independently of the stopping radius. The required
smallness of the high momentum observations may depend on that radius. -/
theorem field_all (supply : Tilt.Supplies) (pm : ∀ i, 0 < m i) (q : Fin 6 → ℝ)
    (pa : 1 ≤ A) (C H S ρ F : ℝ) :
    ∃ X ≥ 0, ∀ L ≥ A, ∀ (G : ℝ → Cell → Cell) (J : ℝ),
      ∃ η > 0, ∀ {α : Fin 6 → ℝ} (_ha : ∀ i, 0 ≤ α i),
      ∃ δ₀ > (0:ℝ), ∀
      {rate : Fin 6 → ℝ → ℝ} (_law : rate = fun i t => α i / t^3)
      (h : ∀ i, Measurable (rate i)), ∀ {T M N P R δ : ℝ} {a : Source q T ρ M N P G}
        {k : MaxwellGroup.Kernel} {p : 0 ≤ T} {D : Flight.Field} {x₀ : Total}
        {u₀ : MaxwellGroup.State} {u : History T} {f : ℝ → Total}
        {r : Pulse a h m pm k p D δ R x₀ u₀ u f}, δ ≤ δ₀ → Budget r C H A L S J →
        (∀ φ ψ : ScalarTest, HasCompactSupport (⇑ψ) → MaxwellGroup.divergence u₀ φ ψ = 0) →
        ∀ {ε : ℝ}, k.UnitAt ε →
        (∀ t ∈ Icc 0 T, ∀ x : Space,
          ‖readE (k.observe (MaxwellGroup.free t u₀) x)‖ ≤ F ∧
          ‖readB (k.observe (MaxwellGroup.free t u₀) x)‖ ≤ F) →
        ∀ {τ : ℝ}, 0 < τ → τ ≤ T →
        (∀ x : Space, ∀ᵐ t ∂volume.restrict (Icc 0 τ), scan A f (doubled k x) t ≤ η) →
        ∀ t ∈ Icc 0 τ, size k p u H t ≤ X := by
  let e (i : Fin 3) : Space := EuclideanSpace.single i 1
  choose X _ v using fun i => driven_all supply pm q pa C H S ρ (e i)
  let W := max F ‖X‖
  have pW : 0 ≤ W := (norm_nonneg _).trans (le_max_right _ _)
  refine ⟨fieldBound W H S,by unfold fieldBound; positivity,?_⟩
  intro L la G J
  choose η pe w using fun i => v i L la G J
  obtain ⟨i,_,m⟩ := Finset.exists_min_image Finset.univ η Finset.univ_nonempty
  refine ⟨η i,pe i,?_⟩
  intro α ha
  choose δ₀ p₀ v₀ using fun i => w i ha
  obtain ⟨j,_,g⟩ := Finset.exists_min_image Finset.univ δ₀ Finset.univ_nonempty
  refine ⟨δ₀ j,p₀ j,?_⟩
  intro rate law h T M N P R δ a k p D x₀ u₀ u f r fine cap z ε unit freeE τ pt le sm
  have good (x : Space) (j : Fin 3) {s} (hs : s ∈ Icc 0 τ) :
      scan A f (doubled k x) s ≤ η j := by
    obtain ⟨ck,hk,_⟩ := doubled_ok k unit x
    exact (scan_every ck.continuous hk r.evolution.equation.cont A pt (sm x) hs).trans
      (m j (Finset.mem_univ j))
  have d (i : Fin 3) : X i ≤ W :=
    ((le_abs_self _).trans (norm_le_pi_norm X i)).trans (le_max_right _ _)
  have aux (i : Fin 3) (t : ℝ) (pt : 0 ≤ t) :
      X i + X i * (∫ s in (0:ℝ)..t, size k p u H s) ≤
      W + W * ∫ s in (0:ℝ)..t, size k p u H s :=
    add_le_add (d i) (mul_le_mul_of_nonneg_right (d i) (size_integral k p u H pt))
  refine size_gronwall (u₀ := u₀) pW le (le.trans cap.caps.time)
    (fun t ht x => (freeE t (Icc_subset_Icc_right le ht) x).1.trans (le_max_left _ _))
    (fun t ht x => (freeE t (Icc_subset_Icc_right le ht) x).2.trans (le_max_left _ _)) ?_ ?_
  · exact fun s hs x i => (v₀ i law h (fine.trans (g i (Finset.mem_univ i))) cap z unit ⟨s,Icc_subset_Icc_right le hs⟩ x
      (fun _ h => good x i (Icc_subset_Icc_right hs.2 h))).1.trans (aux i s hs.1)
  exact fun s hs x i => (v₀ i law h (fine.trans (g i (Finset.mem_univ i))) cap z unit ⟨s,Icc_subset_Icc_right le hs⟩ x
      (fun _ h => good x i (Icc_subset_Icc_right hs.2 h))).2.trans (aux i s hs.1)

end Tail
end Retarded

end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Pulse
