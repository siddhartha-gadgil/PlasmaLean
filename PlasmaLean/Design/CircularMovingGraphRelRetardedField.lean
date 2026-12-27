/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphRelRetardedCone
public import PlasmaLean.Design.CircularMovingGraphRelRetardedDriven
public import PlasmaLean.Design.CircularMovingGraphRelRetardedGronwallStop

/-! # The fixed-momentum supremum estimate for the smoothed Maxwell history -/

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

variable {m : Fin 6 → ℝ} {rate : Fin 6 → ℝ → ℝ} {L : ℝ}

theorem driven_uniform (pm : ∀ i, 0 < m i) (q : Fin 6 → ℝ)
    (h : ∀ i, Measurable (rate i))
    (sg : Sample.Singular L rate) (C H S ρ : ℝ) (e : Space) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ {T M N P R δ : ℝ} {G : ℝ → Cell → Cell} {a : Source q T ρ M N P G}
        {k : MaxwellGroup.Kernel} {p : 0 ≤ T} {D : Flight.Field} {x₀ : Total}
        {u₀ : MaxwellGroup.State} {u : History T} {f : ℝ → Total}
        {r : Pulse a h m pm k p D δ R x₀ u₀ u f}, Caps r C H L S →
        (∀ φ ψ : ScalarTest, HasCompactSupport (⇑ψ) → MaxwellGroup.divergence u₀ φ ψ = 0) →
        ∀ {ε : ℝ}, k.UnitAt ε → ∀ t : MaxwellGroup.Window T, ∀ x : Space,
        let Z := k.observe (u t - MaxwellGroup.free t.val u₀) x
        let B := A + A * ∫ s in (0:ℝ)..t.val, size k p u H s
        |⟪readE Z,e⟫| ≤ B ∧ |⟪readB Z,e⟫| ≤ B := by
  obtain ⟨X,px,v⟩ := cone_uniform pm q (electric_smooth pm q e) (charge_cont pm q e)
    h sg C H S ρ
  obtain ⟨Y,py,w⟩ := cone_uniform (c := 0) pm q (magnetic_smooth pm q e)
    (fun _ => continuous_const) h sg C H S ρ
  refine ⟨max X Y,px.trans (le_max_left _ _),?_⟩
  intro T M N P R δ G a k p D x₀ u₀ u f r cap z ε unit t x
  obtain ⟨ck,hk,nk⟩ := doubled_ok k unit x
  obtain ⟨d,j⟩ := r.driven_moments z t x e
  have l := size_integral k p u H t.property.1
  dsimp only
  rw [d,j]
  constructor
  · exact (v cap ck hk nk.le _ t.property).trans (add_le_add (le_max_left _ _)
      (mul_le_mul_of_nonneg_right (le_max_left _ _) l))
  · exact (w cap ck hk nk.le _ t.property).trans (add_le_add (le_max_right _ _)
      (mul_le_mul_of_nonneg_right (le_max_right _ _) l))

/-- The constant is chosen before the stopped interval, spatial radius,
kernel, rotation step, controlled reaction operator and initial state. -/
theorem field_uniform (pm : ∀ i, 0 < m i) (q : Fin 6 → ℝ)
    (h : ∀ i, Measurable (rate i))
    (sg : Sample.Singular L rate) (C H S ρ : ℝ) (F : ℝ) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ {T M N P R δ : ℝ} {G : ℝ → Cell → Cell} {a : Source q T ρ M N P G}
        {k : MaxwellGroup.Kernel} {p : 0 ≤ T} {D : Flight.Field} {x₀ : Total}
        {u₀ : MaxwellGroup.State} {u : History T} {f : ℝ → Total}
        {r : Pulse a h m pm k p D δ R x₀ u₀ u f}, Caps r C H L S →
        (∀ φ ψ : ScalarTest, HasCompactSupport (⇑ψ) → MaxwellGroup.divergence u₀ φ ψ = 0) →
        ∀ {ε : ℝ}, k.UnitAt ε →
        (∀ t ∈ Icc 0 T, ∀ x : Space,
          ‖readE (k.observe (MaxwellGroup.free t u₀) x)‖ ≤ F ∧
          ‖readB (k.observe (MaxwellGroup.free t u₀) x)‖ ≤ F) →
        ∀ t ∈ Icc 0 T, size k p u H t ≤ A := by
  let e (i : Fin 3) : Space := EuclideanSpace.single i 1
  choose X _ v using fun i => driven_uniform pm q h sg C H S ρ (e i)
  let A := max F ‖X‖
  have pA : 0 ≤ A := (norm_nonneg _).trans (le_max_right _ _)
  refine ⟨fieldBound A H S,by unfold fieldBound; positivity,?_⟩
  intro T M N P R δ G a k p D x₀ u₀ u f r cap z ε unit freeE
  have d (i : Fin 3) : X i ≤ A :=
    ((le_abs_self _).trans (norm_le_pi_norm X i)).trans (le_max_right _ _)
  have aux (i : Fin 3) (t : ℝ) (pt : 0 ≤ t) :
      X i + X i * (∫ s in (0:ℝ)..t, size k p u H s) ≤
      A + A * ∫ s in (0:ℝ)..t, size k p u H s :=
    add_le_add (d i) (mul_le_mul_of_nonneg_right (d i) (size_integral k p u H pt))
  refine size_gronwall (u₀ := u₀) pA le_rfl cap.time
    (fun t ht x => (freeE t ht x).1.trans (le_max_left _ _))
    (fun t ht x => (freeE t ht x).2.trans (le_max_left _ _)) ?_ ?_
  · exact fun s hs x i => (v i cap z unit ⟨s,hs⟩ x).1.trans (aux i s hs.1)
  exact fun s hs x i => (v i cap z unit ⟨s,hs⟩ x).2.trans (aux i s hs.1)

end Retarded

end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Pulse
