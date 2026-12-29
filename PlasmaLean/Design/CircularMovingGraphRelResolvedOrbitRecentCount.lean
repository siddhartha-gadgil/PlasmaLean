/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedOrbitRecent

/-! # Count contacts using only entries and occupation on one magnetic band -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
open Fields MeasureTheory Set Filter Topology Metric
open Bath.Burn Bath.Burn.Rel
open scoped NNReal ENNReal ContDiff RealInnerProductSpace
open Layer Flight.Species Kernel
namespace Matched.Resolved

open Rel.Mild Mild.Pulse Spatial Cuts MaxwellGroup
open scoped Classical Interval
namespace Orbit
open Gross.Tree.Kinetic
open Bath.Burn.Retain


variable {W D : Set Space} {y : SI.System W} {i : Fin 4} {z : Book} {R : Measure Book}
variable {a b t r ℓ : ℝ} {B : Space → Space} {k : Collar B}

variable {P Δ : ℝ} {U : Set Space}

variable {V : ℝ}

open Grazing

/-- The entry point is the initial point for a particle present at launch,
and the creation point for a particle born after launch. -/
def arriving (A : Set Space) := {z : Book | (z first).2.1 ∈ A}

def timeMass (A : Set Space) (y : SI.System W) (i : Fin 4) :=
  ∫⁻ t in I, ∫⁻ x in A, SI.phase (y.u i) t x univ

theorem Collar.width_nonneg (k : Collar B) (l : 0 < ℓ) (p : 0 ≤ P) (v : 0 ≤ V)
    (d : 0 < Δ) (i : Fin 4) : 0 ≤ k.width ℓ (Collar.coupling i) P V Δ := by
  have a := k.nonnegA
  have c := k.nonnegC
  unfold width
  positivity

theorem union_bound (u : Gross.Tree.Kinetic.Process D y i R)
    (f : Aligned k y ℓ) (l : 0 < ℓ)
    (j : ∀ᵐ z ∂R, Free y i z)
    (m : ∀ᵐ z ∂R, (z first).1 < (z last).1 → Cap k ℓ z P)
    (p : 0 ≤ P) (v : 0 ≤ V) (s : Speed i P V) (d : 0 < Δ)
    (n : k.width ℓ (Collar.coupling i) P V Δ < k.δ)
    (c : U ⊆ k.sheet) :
    R (reaching U ℓ) ≤ R (arriving (k.band ℓ i P V Δ)) +
      timeMass (k.band ℓ i P V Δ) y i / ENNReal.ofReal Δ := by
  let A := k.band ℓ i P V Δ
  let E := {z | ENNReal.ofReal Δ ≤ dwell A z}
  have a := k.band_meas ℓ i P V Δ
  have b : R (reaching U ℓ) ≤ R (arriving A ∪ E) := by
    apply measure_mono_ae
    filter_upwards [j,m,u.histories] with z h q r
    intro e
    have o := h.moves.ordered
    have x : particlePosition z (z first).1 = (z first).2.1 :=
      congrArg (fun t : Gross.Tree.Kinetic.State => t.2.1)
        (r.2.2.2.1 (z first).1 ⟨(h.limits (left_mem_Icc.mpr o)).1,le_rfl⟩)
    rcases o.eq_or_lt with g|g
    · left
      change (z first).2.1 ∈ A
      rw [← x]
      obtain ⟨t,t₀,u₀⟩ := e
      have a := c u₀
      rw [(t₀.1.antisymm (t₀.2.trans g.ge))]
      exact ⟨subset_closure a.1,by change |k.h (trace ℓ z t)| ≤ _; rw [a.2,abs_zero]; exact k.width_nonneg l p v d i⟩
    rcases h.residence f l (q g) s n c e with r|r
    · rw [x] at r
      exact Or.inl r
    exact Or.inr r
  refine b.trans ((measure_union_le _ _).trans (add_le_add le_rfl ?_))
  exact (meas_ge_le_lintegral_div (dwell_meas a).aemeasurable
    (ENNReal.ofReal_pos.mpr d).ne' ENNReal.ofReal_ne_top).trans
      (ENNReal.div_le_div_right (dwell_le u a) _)

end Orbit
end Matched.Resolved
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
