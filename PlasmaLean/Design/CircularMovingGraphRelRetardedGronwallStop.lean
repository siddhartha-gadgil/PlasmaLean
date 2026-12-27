/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelRetardedGronwall

/-! # Gronwall bound on the retarded field -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Pulse.Retarded
open Fields MeasureTheory Set Filter Topology Flight Flight.Species MaxwellGroup Metric
open scoped RealInnerProductSpace ContDiff

variable {P L T H M S : ℝ} {k : MaxwellGroup.Kernel} {p : 0 ≤ T} {u : History T}
    {q : Fin 6 → ℝ}

theorem envelope_size (q : Fin 6 → ℝ) (P : ℝ) {s : ℝ} (ps : 0 ≤ s)
    (b : ∀ y ∈ Icc 0 s, size k p u H y ≤ M) :
    envelope P q k p u s ≤ P + s * (‖q‖ * M) := by
  have g := intervalIntegral.integral_mono_on (μ:=volume) ps
    ((electricRate_cont q k p u).intervalIntegrable 0 s)
    (intervalIntegrable_const (c:=‖q‖ * M)) fun y hy =>
      mul_le_mul_of_nonneg_left ((size_E k p u H y).trans (b y hy)) (norm_nonneg q)
  rw [intervalIntegral.integral_const,sub_zero,smul_eq_mul] at g
  exact add_le_add le_rfl g

theorem stop_full (stop : FirstStop S L P q k p u)
    (b : ∀ y ∈ Icc 0 T, size k p u H y ≤ M)
    (small : P + T * (‖q‖ * M) < L) :
    T = S ∧ envelope P q k p u T < L :=
  stop.endpoint.resolve_left ((envelope_size q P p b).trans_lt small).ne

/-- Uniform strictly positive time to any contact when the initial budget has slack. -/
theorem stop_lower (stop : FirstStop S L P q k p u)
    (b : ∀ y ∈ Icc 0 T, size k p u H y ≤ M) :
    min S ((L-P)/(1 + ‖q‖ * M)) ≤ T := by
  rcases stop.endpoint with e|e
  · have m := (zero_le_one.trans (size_one k p u H 0)).trans (b 0 ⟨le_rfl,p⟩)
    apply (min_le_right _ _).trans
    rw [div_le_iff₀ (by positivity)]
    have v := envelope_size q P p b
    rw [e] at v
    linarith
  exact (min_le_left _ _).trans_eq e.1.symm

end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Pulse.Retarded
