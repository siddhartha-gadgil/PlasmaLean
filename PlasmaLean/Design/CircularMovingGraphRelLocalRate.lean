/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphRelLocalProduct

/-! # Quantitative bounds for an incident reaction law -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel

open MeasureTheory Set PlasmaLean.Contract
open scoped NNReal

open Fields Real
open scoped RealInnerProductSpace

namespace Kernel

open Filter Topology Metric
open scoped ContDiff

namespace Local

/-- Integral norm, applicable to signed differences and to pair densities. -/
def normOne {X : Type*} [MeasurableSpace X] (μ : Measure X) (f : X → ℝ) :=
  ∫ x, ‖f x‖ ∂μ

/-- The physical scaling includes the conversion from the tabulated reaction
rate to the common density and time units. -/
def scaledRate (c q : ℝ) (p : Space × Space) := q * accepted c p

/-- A signed bounded pair kernel. This also covers rates multiplied by
observables of an accepted incoming pair or of an emitted product. -/
structure BoundedPair (k : Space × Space → ℝ) (M : ℝ) : Prop where
  meas : Measurable k
  bound : ∀ y, ‖k y‖ ≤ M

variable {μ ν : Measure Space} {k : Space × Space → ℝ}
    {f g f' g' : Space → ℝ} {M c : ℝ}

/-- The exact laboratory channel has a uniform quantitative kernel bound. -/
theorem scaledRate_bound (hc : c ∈ Icc (52000:ℝ) 52002) (q : ℝ) :
    BoundedPair (scaledRate c q) (‖q‖ * 16.9) := by
  refine ⟨measurable_const.mul (accepted_smooth c).continuous.measurable,fun y => ?_⟩
  obtain ⟨s,b⟩ := accepted_range hc y
  rw [scaledRate,norm_mul,Real.norm_of_nonneg s]
  exact mul_le_mul_of_nonneg_left b (norm_nonneg _)

/-- Symmetry of the estimates under exchange of the two fuels. -/
theorem BoundedPair.flip (h : BoundedPair k M) : BoundedPair (k ∘ Prod.swap) M :=
  ⟨h.meas.comp measurable_swap,fun y => h.bound y.swap⟩

/-- Multiplication by a bounded measurable pair test. -/
theorem BoundedPair.test (h : BoundedPair k M) {F : Space × Space → ℝ}
    (m : Measurable F) {C : ℝ} (b : ∀ y, ‖F y‖ ≤ C) : BoundedPair (k * F) (M*C) := by
  refine ⟨h.meas.mul m,fun y => ?_⟩
  rw [Pi.mul_apply,norm_mul]
  exact mul_le_mul (h.bound y) (b y) (norm_nonneg _) ((norm_nonneg _).trans (h.bound y))

/-- The joint event density with respect to the incoming reference measures. -/
def pairDensity (k : Space × Space → ℝ) (f g : Space → ℝ) (y : Space × Space) :=
  k y * (f y.1 * g y.2)

/-- Total accepted rate. A test may also be incorporated into k. -/
def count (μ ν : Measure Space) (k : Space × Space → ℝ) (f g : Space → ℝ) :=
  ∫ y, pairDensity k f g y ∂μ.prod ν

/-- Joint event integrability imposes no finite-volume requirement. -/
theorem BoundedPair.integrable (h : BoundedPair k M)
    (i : Integrable f μ) (j : Integrable g ν) :
    Integrable (pairDensity k f g) (μ.prod ν) :=
  (i.mul_prod j).bdd_mul h.meas.aestronglyMeasurable (ae_of_all _ h.bound)

/-- The bilinear reaction norm bound with explicit factor. -/
theorem BoundedPair.norm [SFinite μ] [SFinite ν] (h : BoundedPair k M)
    (i : Integrable f μ) (j : Integrable g ν) :
    normOne (μ.prod ν) (pairDensity k f g) ≤ M * (normOne μ f * normOne ν g) := by
  unfold normOne
  rw [← integral_prod_mul,← integral_const_mul]
  refine integral_mono (h.integrable i j).norm ((i.norm.mul_prod j.norm).const_mul _) ?_
  intro y
  simp only [pairDensity,norm_mul]
  exact mul_le_mul_of_nonneg_right (h.bound y) (by positivity)

/-- Quantitative change in the pair density when both populations vary. -/
def pairError (μ ν : Measure Space) (M : ℝ) (f g f' g' : Space → ℝ) :=
  M * (normOne μ (f-f') * normOne ν g) + M * (normOne μ f' * normOne ν (g-g'))

/-- Bilinear Lipschitz bound in the full joint L¹ norm. -/
theorem BoundedPair.pair_lipschitz [SFinite μ] [SFinite ν] (h : BoundedPair k M)
    (i : Integrable f μ) (j : Integrable g ν)
    (i' : Integrable f' μ) (j' : Integrable g' ν) :
    normOne (μ.prod ν) (pairDensity k f g - pairDensity k f' g') ≤
      pairError μ ν M f g f' g' := by
  have e : pairDensity k f g - pairDensity k f' g' =
      pairDensity k (f-f') g + pairDensity k f' (g-g') := by
    ext y
    simp only [Pi.add_apply,Pi.sub_apply,pairDensity]
    ring
  rw [e]
  refine le_trans ?_ (add_le_add (h.norm (i.sub i') j) (h.norm i' (j.sub j')))
  have a := h.integrable (i.sub i') j
  have b := h.integrable i' (j.sub j')
  unfold normOne
  rw [← integral_add a.norm b.norm]
  exact integral_mono (a.add b).norm (a.norm.add b.norm) (fun _ => norm_add_le _ _)

/-- Stability of counts and of all bounded weighted rates. -/
theorem BoundedPair.count_lipschitz [SFinite μ] [SFinite ν] (h : BoundedPair k M)
    (i : Integrable f μ) (j : Integrable g ν)
    (i' : Integrable f' μ) (j' : Integrable g' ν) :
    ‖count μ ν k f g - count μ ν k f' g'‖ ≤ pairError μ ν M f g f' g' := by
  rw [count,count,← integral_sub (h.integrable i j) (h.integrable i' j')]
  exact (norm_integral_le_integral_norm _).trans (h.pair_lipschitz i j i' j')

end Local

end Kernel

end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel
