/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import Mathlib.MeasureTheory.Measure.Basic
public import Mathlib.Algebra.Module.LinearMap.Defs
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Module
public import Mathlib.Tactic.Positivity

/-!
# Finite-time loss at an absorbing magnetic barrier

For the full Lorentz model with elastic pitch-angle scattering, the corrected radial
coordinate is the signed barrier coordinate plus a bounded velocity correction. Its
Itô decomposition has a bounded drift and a martingale. The results below extract the
pathwise excursion forced by a crossing and combine a stopped-path estimate with the
uncovered births and their energy. The stochastic calculus and the equilibrium-dependent
coefficient estimates are inputs. The statement can be applied to each species separately.
-/

public section
namespace PlasmaLean.Kinetic.CollisionalBarrier

/-- In the plane perpendicular to the magnetic field, J is rotation through a right angle.
Inverting the sum of pitch-angle friction and gyromotion cancels perpendicular streaming
in the generator of the corrected coordinate. The same linear identity applies to
Ornstein–Uhlenbeck velocity friction. -/
theorem corrector_cancels {V : Type*} [AddCommGroup V] [Module ℝ V]
    (J : V →ₗ[ℝ] V) (G : V) (hplane : J (J G) = -G)
    (ν Ω : ℝ) (hgyro : Ω ≠ 0) :
    let A := (ν ^ 2 + Ω ^ 2)⁻¹ • (ν • G + Ω • J G)
    G + Ω • J A - ν • A = 0 := by
  dsimp only
  rw [map_smul, map_add, map_smul, map_smul, hplane]
  have hd : ν ^ 2 + Ω ^ 2 ≠ 0 := (add_pos_of_nonneg_of_pos (sq_nonneg ν)
    (sq_pos_of_ne_zero hgyro)).ne'
  match_scalars <;> field_simp [hd] <;> ring

/-- If a path goes from radial coordinate h to zero, a bounded correction at the two
ends and the allowed drift leave a signed martingale drop. The two times may depend on
the whole path; the algebra invokes no optional-stopping theorem. -/
theorem crossing_drop {h cStart cEnd correction drift driftBudget mStart mEnd : ℝ}
    (hstart : |cStart| ≤ correction) (hend : |cEnd| ≤ correction)
    (hdrift : |drift| ≤ driftBudget)
    (hincrement : cEnd - (h + cStart) = drift + mEnd - mStart) :
    h - 2 * correction - driftBudget ≤ mStart - mEnd := by
  have hs := (abs_le.mp hstart).1
  have he := (abs_le.mp hend).2
  have hd := (abs_le.mp hdrift).1
  linarith

/-- A drop of size d forces at least one of two observations outside the open
interval (-d/2,d/2). This permits a maximal inequality from time zero. -/
theorem endpoint_excursion {d mStart mEnd : ℝ} (hdrop : d ≤ mStart - mEnd) :
    d / 2 ≤ |mStart| ∨ d / 2 ≤ |mEnd| := by
  by_contra! h
  have hs := le_abs_self mStart
  have he := neg_le_abs mEnd
  linarith

/-- The same maximal bound controls crossings on any time interval, including the
last passage across a strip. A pointwise strict bound suffices for deterministic replay. -/
theorem no_crossing_of_envelope {h cStart cEnd correction drift driftBudget
    mStart mEnd envelope : ℝ}
    (hstart : |cStart| ≤ correction) (hend : |cEnd| ≤ correction)
    (hdrift : |drift| ≤ driftBudget)
    (hmStart : |mStart| ≤ envelope) (hmEnd : |mEnd| ≤ envelope)
    (hmargin : 2 * correction + driftBudget + 2 * envelope < h) :
    cEnd - (h + cStart) ≠ drift + mEnd - mStart := by
  intro heq
  have drop := crossing_drop hstart hend hdrift heq
  rcases endpoint_excursion drop with hs | he <;> linarith

/-- Number or energy measure of the hitting event. Paths whose births or speeds lie
outside the certified range are charged in full. On the other paths the two crossing
times may be chosen after observing the path. -/
theorem measure_hit_le {Ω Time : Type*} [MeasurableSpace Ω] (P : MeasureTheory.Measure Ω)
    (hit uncovered fast : Set Ω) (M : Ω → Time → ℝ) (d : ℝ)
    (hdrop : ∀ ω ∈ hit, ω ∉ uncovered → ω ∉ fast →
      ∃ s t, d ≤ M ω s - M ω t) :
    P hit ≤ P uncovered + P fast + P {ω | ∃ t, d / 2 ≤ |M ω t|} := by
  let excursion : Set Ω := {ω | ∃ t, d / 2 ≤ |M ω t|}
  have cover : hit ⊆ (uncovered ∪ fast) ∪ excursion := by
    intro ω hhit
    by_cases hu : ω ∈ uncovered
    · exact Or.inl (Or.inl hu)
    by_cases hf : ω ∈ fast
    · exact Or.inl (Or.inr hf)
    obtain ⟨s, t, hst⟩ := hdrop ω hhit hu hf
    rcases endpoint_excursion hst with hs | ht
    · exact Or.inr ⟨s, hs⟩
    · exact Or.inr ⟨t, ht⟩
  calc
    P hit ≤ P ((uncovered ∪ fast) ∪ excursion) := MeasureTheory.measure_mono cover
    _ ≤ P (uncovered ∪ fast) + P excursion := MeasureTheory.measure_union_le _ _
    _ ≤ _ := add_le_add_left (MeasureTheory.measure_union_le uncovered fast) _

end PlasmaLean.Kinetic.CollisionalBarrier
