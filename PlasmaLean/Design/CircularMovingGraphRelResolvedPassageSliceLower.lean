/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedPassageSliceChords
public import PlasmaLean.Design.CircularMovingGraphRelResolvedPassageSliceAlong

/-! # Uniform lower bound on regular level slices -/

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

/-- Every monotone smooth transition across this regular level has
uniformly positive derivative mass on the designated open patch. -/
theorem slice_lower {g : Space → ℝ} {x : Space} {V : Set Space}
    (m : ContDiff ℝ ∞ g) (z : g x = 0) (n : gradient g x ≠ 0)
    (o : IsOpen V) (u : x ∈ V) :
    ∃ c > (0:ℝ), ∃ δ > (0:ℝ), ∀ ψ : ℝ → ℝ, ContDiff ℝ ∞ ψ →
      (∀ t, 0 ≤ deriv ψ t) → (∀ t ≤ -δ, ψ t = 0) → (∀ t ≥ δ, ψ t = 1) →
      ENNReal.ofReal c ≤ ∫⁻ y in V, ENNReal.ofReal (deriv ψ (g y)) := by
  obtain ⟨a,v,r,p,δ,d,C,q,h⟩ := crossing_segments m z n o u
  have pV : 0 < (volume (ball a r)).toReal :=
    ENNReal.toReal_pos (measure_ball_pos volume a p).ne' measure_ball_lt_top.ne
  refine ⟨1/C * (volume (ball a r)).toReal,mul_pos (by positivity) pV,δ,d,?_⟩
  intro ψ s pos lo hi
  let L := fun x : Space => ENNReal.ofReal (deriv ψ (g x))
  let I := Ioc (0:ℝ) 1
  have c : Continuous L :=
    ENNReal.continuous_ofReal.comp ((s.continuous_deriv (by simp)).comp m.continuous)
  have h₁ (y) (hy : y ∈ ball a r) : ENNReal.ofReal (1/C) ≤ ∫⁻ t in I, L (y + t • v) :=
    segment_lower m s pos q (lo _ (h y hy).1) (hi _ (h y hy).2.1)
      (fun t ht => (h y hy).2.2 t ht |>.2)
  have h₂ (t) (ht : t ∈ I) :
      (∫⁻ y in ball a r, L (y + t • v)) ≤ ∫⁻ y in V, L y := by
    rw [(measurePreserving_add_right volume (t • v)).setLIntegral_comp_emb
      (Homeomorph.addRight (t • v)).measurableEmbedding L]
    refine lintegral_mono_set ?_
    rintro _ ⟨y,hy,rfl⟩
    exact ((h y hy).2.2 t ⟨ht.1.le,ht.2⟩).1
  have c₂ : Continuous (fun z : Space × ℝ => L (z.1 + z.2 • v)) :=
    c.comp (continuous_fst.add (continuous_snd.smul continuous_const))
  rw [ENNReal.ofReal_mul (by positivity),ENNReal.ofReal_toReal measure_ball_lt_top.ne]
  calc
    _ = ∫⁻ _ in ball a r, ENNReal.ofReal (1/C) := (setLIntegral_const _ _).symm
    _ ≤ ∫⁻ y in ball a r, ∫⁻ t in I, L (y + t • v) :=
      setLIntegral_mono' measurableSet_ball h₁
    _ = ∫⁻ t in I, ∫⁻ y in ball a r, L (y + t • v) :=
      lintegral_lintegral_swap c₂.aemeasurable
    _ ≤ ∫⁻ _ in I, ∫⁻ y in V, L y := setLIntegral_mono' measurableSet_Ioc h₂
    _ = ∫⁻ y in V, L y := by simp [I, Real.volume_Ioc]

end Passage
end Magnetic
end Orbit
end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
