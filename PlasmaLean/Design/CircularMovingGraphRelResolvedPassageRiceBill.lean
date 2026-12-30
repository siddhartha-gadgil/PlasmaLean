/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedPassageRiceCharge

/-! # Endpoint changes minus active drift for bounded observations -/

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

variable {v w : Book → ℝ → ℝ}

def admissible (D : Set Space) (y : SI.System W) (i : Fin 4) (u : Jet Phase) : Prop :=
  ∀ s ∈ chamber D y i 0 10, u.1 s ∈ Icc (0:ℝ) 1

/-- Time observations for the endpoint terms may differ from the
predictable observations multiplying the drift. -/
def bill (u : Jet Phase) (v w : Book → ℝ → ℝ) (z : Book) :=
  v z 10 * u.1 (travel z 10) - v z 0 * u.1 (travel z 0) - integrate w u.2.1 z

theorem bill_meas (f : Cuts.Regular D) (a : u ∈ tests y i)
    (b : Weight v) (c : Weight w) : Measurable (bill u v w) := by
  obtain ⟨d,m,_⟩ := Maximal.regularity f a
  have h (t : ℝ) : Measurable (fun z => u.1 (travel z t)) :=
    d.measurable.comp (recovered_meas.comp measurable_prodMk_right)
  exact (((b.read 10).mul (h 10)).sub ((b.read 0).mul (h 0))).sub (integral_meas c m)

theorem norm_test (p : Process D y i P) (j : admissible D y i u) :
    ∀ᵐ z ∂P, ∀ t ∈ I, u.1 (travel z t) ∈ Icc (0:ℝ) 1 :=
  p.histories.mono fun _ h t ht => j _ (h.2.2.2.2.2.1 t ht)

theorem bill_bound (f : Cuts.Regular D) (p : Process D y i P) (a : u ∈ tests y i)
    (j : admissible D y i u) (b : Weight v) (c : Weight w) :
    ∀ᵐ z ∂P, ‖bill u v w z‖ ≤ 1 + 1 + total u.2.1 z := by
  obtain ⟨_,m,g⟩ := Maximal.regularity f a
  filter_upwards [norm_test p j,(p.integrable _ m g).1] with z h k
  have q (t : ℝ) (ht : t ∈ I) : ‖v z t * u.1 (travel z t)‖ ≤ 1 := by
    rw [norm_mul,Real.norm_of_nonneg (h t ht).1]
    exact (mul_le_of_le_one_left (h t ht).1 (b.norm z t)).trans (h t ht).2
  exact (norm_sub_le _ _).trans (add_le_add
    ((norm_sub_le _ _).trans (add_le_add (q 10 (by norm_num [I])) (q 0 (by norm_num [I]))))
    (integral_bound c k))

theorem price_integrable (f : Cuts.Regular D) (p : Process D y i P) (a : u ∈ tests y i) :
    Integrable (fun z => 1 + 1 + total u.2.1 z) P := by
  have := p.finite
  obtain ⟨_,m,g⟩ := Maximal.regularity f a
  exact (integrable_const _).add (p.integrable _ m g).2

theorem bill_integrable (f : Cuts.Regular D) (p : Process D y i P) (a : u ∈ tests y i)
    (j : admissible D y i u) (b : Weight v) (c : Weight w) :
    Integrable (bill u v w) P :=
  (price_integrable f p a).mono' (bill_meas f a b c).aestronglyMeasurable
    (bill_bound f p a j b c)

theorem bill_limit (f : Cuts.Regular D) (p : Process D y i P) (a : u ∈ tests y i)
    (j : admissible D y i u) {x r : ℕ → Book → ℝ → ℝ}
    (b : ∀ n, Weight (x n)) (c : ∀ n, Weight (r n))
    (l : ∀ᵐ z ∂P, Tendsto (fun n => x n z 0) atTop (𝓝 (v z 0)))
    (h : ∀ᵐ z ∂P, Tendsto (fun n => x n z 10) atTop (𝓝 (v z 10)))
    (q : ∀ᵐ z ∂P, ∀ᵐ t ∂volume.restrict (slab z),
      Tendsto (fun n => r n z t) atTop (𝓝 (w z t))) :
    Tendsto (fun n => ∫ z, bill u (x n) (r n) z ∂P) atTop
      (𝓝 (∫ z, bill u v w z ∂P)) := by
  obtain ⟨_,m,g⟩ := Maximal.regularity f a
  refine tendsto_integral_of_dominated_convergence _
    (fun n => (bill_meas f a (b n) (c n)).aestronglyMeasurable)
    (price_integrable f p a) (fun n => bill_bound f p a j (b n) (c n)) ?_
  filter_upwards [l,h,q,(p.integrable _ m g).1] with z x₀ x₁ t k
  exact ((x₁.mul tendsto_const_nhds).sub (x₀.mul tendsto_const_nhds)).sub
    (integral_limit c m k t)

end Rice
end Passage
end Magnetic
end Orbit
end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
