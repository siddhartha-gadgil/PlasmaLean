/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedPassageRatioFloor

/-! # Comparing one-way flux with contact mass -/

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

open Gross.Tree.Kinetic Gross.Tree.Kinetic.Joint

variable {R : Measure Book} {U H : Set Space} {ℓ r n c C : ℝ}

/-- Bounds for the mass itself. Positivity of the measured stock is
enough to treat both extended-real contact inequalities in real units. -/
theorem visitor_bounds (p : 0 < ℓ) (q : 0 < r) (t : 0 < n) (l : 0 < c) (h : 0 < C)
    (a : R.real (Crossing.residents (Gross.region H ℓ) 0) = ℓ^3*n)
    (b : Floor R U H ℓ (c/(r*ℓ))) (d : AllContacts R U H ℓ (C/(r*ℓ))) :
    0 < R.real (reaching U ℓ) ∧
    R.real (reaching U ℓ) ∈ Icc (ℓ^2*n*c/r) (ℓ^2*n*C/r) := by
  let A := Crossing.residents (Gross.region H ℓ) 0
  have f : R A ≠ ⊤ := by
    intro e
    have z : 0 < R.real A := a.symm ▸ (by positivity : (0:ℝ) < ℓ^3*n)
    simp [measureReal_def,e] at z
  have k : ENNReal.ofReal (C/(r*ℓ)) * R A ≠ ⊤ :=
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top f
  have v : R (reaching U ℓ) ≠ ⊤ := ne_top_of_le_ne_top k d
  have w := ENNReal.toReal_mono v b
  have i := ENNReal.toReal_mono k d
  rw [ENNReal.toReal_mul,ENNReal.toReal_ofReal (by positivity)] at w i
  change c/(r*ℓ)*R.real A ≤ R.real _ at w
  change R.real _ ≤ C/(r*ℓ)*R.real A at i
  change R.real A = _ at a
  rw [a,show c/(r*ℓ)*(ℓ^3*n) = ℓ^2*n*c/r by field_simp] at w
  rw [a,show C/(r*ℓ)*(ℓ^3*n) = ℓ^2*n*C/r by field_simp] at i
  exact ⟨lt_of_lt_of_le (by positivity) w,w,i⟩

theorem compare_ratio (p : 0 < ℓ) (q : 0 < r) (t : 0 < n) (l : 0 < c) (h : 0 < C)
    {m a : ℝ} (pm : 0 < m) (pa : 0 < a)
    (b : m ∈ Icc (ℓ^2*n*c/r) (ℓ^2*n*C/r)) :
    ℓ^2*a/2/m ∈ Icc ((a/2/n)/C*r) ((a/2/n)/c*r) := by
  constructor
  · rw [le_div_iff₀ pm]
    refine (mul_le_mul_of_nonneg_left b.2 (by positivity)).trans_eq ?_
    field_simp
  · rw [div_le_iff₀ pm]
    refine le_trans ?_ (mul_le_mul_of_nonneg_left b.1 (by positivity))
    exact le_of_eq (by field_simp)

end Passage
end Magnetic
end Orbit
end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
