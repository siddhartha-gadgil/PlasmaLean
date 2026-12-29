/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelMatchedSources

/-! # Determining the required device length and fixed-width launch -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
open Fields MeasureTheory Set Filter Topology Metric
open Bath.Burn Bath.Burn.Rel
open scoped NNReal ENNReal ContDiff RealInnerProductSpace

open Layer
namespace Matched

open Edge Flight.Species Kernel
variable {a : Preparation} {c N : ℝ} (z : Zone a c N)
  {Ω : Set Space} {q η w L A B : ℝ}

variable {g : Sources}

theorem LayerBounds.admissible (h : LayerBounds A B w L Ω g)
    (a : 0 < A) (b : 0 < B) (i : 0 < η) (e : width A B η ≤ w) (m : B*w/η ≤ L) :
    Admissible η (B*ceiling) g.data := by
  have p := (width_pos a b i).trans_le e
  have l := lt_of_lt_of_le (by positivity : 0 < B*w/η) m
  refine ⟨fun x => cold_range (h.unit x),h.nonneg a,
    fun x => cold_cap (h.unit x) b.le (h.pressure x).2,
    fun x => cold_current (h.unit x) a b i (h.current x) (h.pressure x).1 e,?_⟩
  intro x v
  have t : B * (w/L) ≤ η := by
    rw [← mul_div_assoc,div_le_iff₀ l,mul_comm η]
    exact (div_le_iff₀ i).mp m
  exact (h.stress x v).trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right t (h.nonneg a x)) (sq_nonneg _))

/-- The uniform error and exact agreement statements refer to the
same phase-space law as the launch, including all inactive species. -/
structure Agreement (z : Zone a c N) (q w L D : ℝ) (g : Sources) : Prop where
  sup : ∀ x, 1/2 ≤ g.mass x → g.current x = 0 → ∀ d : ℝ, g.pressure x = 32*d → ∀ y,
    |launch z q g.data (x,y) - distribution z d y| ≤ D * (w/L)
  outside : ∀ x, 1/2 ≤ g.mass x → g.current x = 0 → g.stress x = 0 →
    ∀ d : ℝ, g.pressure x = 32*d → ∀ y, launch z q g.data (x,y) = distribution z d y

theorem agreement (b : 0 < B) :
    ∃ D : ℝ, 0 < D ∧ ∀ (A w L : ℝ) (Ω : Set Space) (g : Sources) (q : ℝ),
      0 < w → 0 < L → LayerBounds A B w L Ω g → Agreement z q w L D g := by
  obtain ⟨C,p,t⟩ := perturbation z
  refine ⟨C*B*B,by positivity,?_⟩
  intro A w L Ω g q pw pl h
  constructor
  · intro x m u d e y
    simp only [launch,Sources.data,cold_high m,u,e]
    apply (t q d _ (g.stress x) (h.stress x) y).trans
    have v := (h.pressure x).2.trans (mul_le_of_le_one_right b.le (h.unit x).2)
    nlinarith only [mul_le_mul_of_nonneg_left v (by positivity : 0 ≤ C*(B*(w/L)))]
  intro x m u s d e y
  simp only [launch,Sources.data,cold_high m,u,s,e]
  exact congrFun (unmodulated z q d) y

end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
