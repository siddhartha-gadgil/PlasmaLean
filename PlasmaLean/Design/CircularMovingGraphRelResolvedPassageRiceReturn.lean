/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedPassageRiceTail

/-! # Return statistics from a physical directional count -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
open Fields MeasureTheory Set Filter Topology Metric
open Bath.Burn Bath.Burn.Rel
open scoped NNReal ENNReal ContDiff RealInnerProductSpace
namespace Matched
namespace Resolved
namespace Orbit
namespace Magnetic
namespace Passage

namespace Rice

open Mild.Pulse.Spatial Cuts Bath.Burn.Retain Gross.Tree.Kinetic
open scoped Classical

variable {W D A : Set Space} {y : SI.System W} {i : Fin 4} {z : Book} {P : Measure Book}

open Gross.Tree Gross.Transition

variable {u : Jet Phase} {σ : ℝ}

variable {T U : Set Space} {ℓ H L a Z : ℝ}

/-- Visitor measure scales as area/a. The mean number of passages per
visitor scales as a. A fixed fraction of all passages occurs on histories
with at least the corresponding multiple of a repetitions. -/
structure Returns (P : Measure Book) (T U : Set Space) (ℓ σ Z a L H : ℝ) : Prop where
  coefficient : 0 < Z
  visitors : 0 < P.real (reaching U ℓ)
  measurable : NullMeasurableSet (reaching U ℓ) P
  total : Exact P (Gross.region T ℓ) σ (ℓ^2*Z)
  mean : (⨍ z in reaching U ℓ, (passages (Gross.region T ℓ) σ z).toReal ∂P) ∈
    Icc (Z/H*a) (Z/L*a)
  tail : ∀ ε ∈ Icc (0:ℝ) 1,
    let f z := (passages (Gross.region T ℓ) σ z).toReal
    (1-ε)*(ℓ^2*Z) ≤ ∫ z in {z | ε*(Z/H*a) < f z}, f z ∂P

theorem mean_bounds (p : 0 < L) (q : 0 < H) (r : 0 < a)
    (l : 0 < ℓ) (z : 0 < Z) {N : ℝ} (j : N ∈ Icc (L/a*ℓ^2) (H/a*ℓ^2)) :
    0 < N ∧ (ℓ^2*Z)/N ∈ Icc (Z/H*a) (Z/L*a) := by
  have n := (show 0 < L/a*ℓ^2 by positivity).trans_le j.1
  refine ⟨n,(le_div_iff₀ n).mpr ?_,(div_le_iff₀ n).mpr ?_⟩
  · exact (mul_le_mul_of_nonneg_left j.2 (by positivity)).trans_eq (by field_simp)
  exact (mul_le_mul_of_nonneg_left j.1 (by positivity)).trans'
    (le_of_eq (by field_simp))

theorem returns (p : Process D y i P) (l : 0 < ℓ) (b : IsOpen T) (k : frontier T ⊆ U)
    (m : IsClosed U) (u : 0 < L) (v : 0 < H) (f : 0 < a) (z : 0 < Z)
    (q : P.real (reaching U ℓ) ∈ Icc (L/a*ℓ^2) (H/a*ℓ^2))
    (e : Exact P (Gross.region T ℓ) σ (ℓ^2*Z)) :
    Returns P T U ℓ σ Z a L H := by
  have := p.finite
  obtain ⟨n,h⟩ := mean_bounds u v f l z q
  have t : IsOpen (Gross.region T ℓ) :=
    (Homeomorph.smulOfNeZero ℓ l.ne' : Space ≃ₜ Space).isOpenMap _ b
  have j := e.visitors p l k
  refine ⟨z,n,visitors_meas p m l,e,?_,?_⟩
  · rw [setAverage_eq,j,smul_eq_mul,← div_eq_inv_mul]
    exact h
  intro ε s
  exact passage_tail (measurable t.measurableSet σ).ennreal_toReal (fun _ => ENNReal.toReal_nonneg)
    e.integrable j ((le_div_iff₀ n).mp h.1) (by positivity) s.1

end Rice
end Passage
end Magnetic
end Orbit
end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
