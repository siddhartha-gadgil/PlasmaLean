/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelRetardedGronwallBase

/-! # Gronwall bound on the retarded field -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Pulse.Retarded
open Fields MeasureTheory Set Filter Topology Flight Flight.Species MaxwellGroup Metric
open scoped RealInnerProductSpace ContDiff

variable {A H S τ T : ℝ} {k : MaxwellGroup.Kernel} {p : 0 ≤ T} {u : History T}
    {u₀ : MaxwellGroup.State}

def fieldBound (A H S : ℝ) := (1+|H|+8*A) * Real.exp (6*A*S)

/-- Uniform estimate up to any stopping time, given separate component estimates. -/
theorem size_gronwall (a : 0 ≤ A) (le : τ ≤ T) (l : τ ≤ S)
    (freeE : ∀ s ∈ Icc 0 τ, ∀ x, ‖readE (k.observe (MaxwellGroup.free s u₀) x)‖ ≤ A)
    (freeB : ∀ s ∈ Icc 0 τ, ∀ x, ‖readB (k.observe (MaxwellGroup.free s u₀) x)‖ ≤ A)
    (driveE : ∀ s, ∀ hs : s ∈ Icc 0 τ, ∀ (x : Space) (i : Fin 3),
      |⟪readE (k.observe (u ⟨s,hs.1,hs.2.trans le⟩ - MaxwellGroup.free s u₀) x),
        EuclideanSpace.single i 1⟫| ≤ A + A * ∫ y in (0:ℝ)..s, size k p u H y)
    (driveB : ∀ s, ∀ hs : s ∈ Icc 0 τ, ∀ (x : Space) (i : Fin 3),
      |⟪readB (k.observe (u ⟨s,hs.1,hs.2.trans le⟩ - MaxwellGroup.free s u₀) x),
        EuclideanSpace.single i 1⟫| ≤ A + A * ∫ y in (0:ℝ)..s, size k p u H y)
    (t : ℝ) (ht : t ∈ Icc 0 τ) : size k p u H t ≤ fieldBound A H S := by
  have pg (s : ℝ) : 0 ≤ size k p u H s := zero_le_one.trans (size_one k p u H s)
  refine scalar_gronwall (size_cont k p u H) pg (B:=1+|H|+8*A) (D:=6*A)
    (by positivity) (by positivity) l ?_ t ht
  intro s hs
  let D := A + A * ∫ y in (0:ℝ)..s, size k p u H y
  have d : 0 ≤ D := add_nonneg a (mul_nonneg a
    (intervalIntegral.integral_nonneg hs.1 fun y _ => pg y))
  have hE : ‖observedE k p u s‖ ≤ A + 3*D := by
    apply (BoundedContinuousFunction.norm_le (by positivity)).mpr
    intro x
    change ‖readE (k.observe (u (projIcc 0 T p s)) x)‖ ≤ _
    rw [projIcc_of_mem p (show s ∈ Icc 0 T from ⟨hs.1,hs.2.trans le⟩)]
    exact read_bound k readE _ _ x d (freeE s hs x) (driveE s hs x)
  have hB : ‖observedB k p u s‖ ≤ A + 3*D := by
    apply (BoundedContinuousFunction.norm_le (by positivity)).mpr
    intro x
    change ‖readB (k.observe (u (projIcc 0 T p s)) x)‖ ≤ _
    rw [projIcc_of_mem p (show s ∈ Icc 0 T from ⟨hs.1,hs.2.trans le⟩)]
    exact read_bound k readB _ _ x d (freeB s hs x) (driveB s hs x)
  unfold D at hE hB
  rw [size]
  linarith

end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Pulse.Retarded
