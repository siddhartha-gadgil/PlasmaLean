/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphRelDaughterSmooth

/-! # Moment and gradient bounds for compact gain integrals -/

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

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {F : X → Space × Space → ℝ}

/-- Momentum or parameter derivative of a compact sample integral's integrand. -/
def sampleDerivative {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (F : X → Space × Space → Y) (x : X) (u : Space × Space) :=
  fderiv ℝ (fun z => F z u) x

/-- Joint continuity of this partial derivative. -/
theorem sampleDerivative_continuous {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {F : X → Space × Space → Y} (r : ContDiff ℝ 1 (Function.uncurry F)) :
    Continuous (Function.uncurry (sampleDerivative F)) := by
  have a : ContDiff ℝ 1 (Function.uncurry
      (fun z : X × Space × Space => fun x : X => F x z.2)) :=
    r.comp (contDiff_snd.prodMk contDiff_fst.snd)
  exact (a.fderiv (contDiff_fst (n := 0)) (by simp)).continuous

/-- The derivative commutes with the compact average. Only continuity of
the first derivatives is used. -/
theorem derivative_average (r : ContDiff ℝ 1 (Function.uncurry F)) (x : X) [ProperSpace X] :
    fderiv ℝ (fun z => ∫ u in samples, F z u ∂volume.prod angles) x =
      ∫ u in samples, sampleDerivative F x u ∂volume.prod angles := by
  have t := sampleDerivative_continuous r
  have c (z : X) : Continuous (F z) :=
    r.continuous.comp ((continuous_const (y := z)).prodMk continuous_id)
  have d : Continuous (sampleDerivative F x) :=
    t.comp ((continuous_const (y := x)).prodMk continuous_id)
  obtain ⟨C,b⟩ := ((isCompact_closedBall x 1).prod samples_compact).exists_bound_of_continuousOn
    t.continuousOn
  refine (hasFDerivAt_integral_of_dominated_of_fderiv_le
    (F := F) (F' := sampleDerivative F) (bound := fun _ => C)
    (closedBall_mem_nhds x zero_lt_one) (Eventually.of_forall fun z => (c z).aestronglyMeasurable)
    ((c x).continuousOn.integrableOn_compact samples_compact)
    d.aestronglyMeasurable ?_ (integrableOn_const samples_compact.measure_lt_top.ne) ?_).fderiv
  · filter_upwards [ae_restrict_mem samples_compact.measurableSet] with u hu
    exact fun y hy => b (y,u) ⟨hy,hu⟩
  · refine ae_of_all _ fun u z _ => ?_
    have v : ContDiff ℝ 1 (fun y => F y u) :=
      r.comp (contDiff_id.prodMk (contDiff_const (c := u)))
    exact (v.differentiable (by simp) z).hasFDerivAt

/-- A pointwise gradient majorant can be integrated over the compact sample law. -/
theorem derivative_average_bound [ProperSpace X] (r : ContDiff ℝ 1 (Function.uncurry F))
    (x : X) {G : Space × Space → ℝ} (t : Continuous G)
    (b : ∀ u ∈ samples, ‖sampleDerivative F x u‖ ≤ G u) :
    ‖fderiv ℝ (fun z => ∫ u in samples, F z u ∂volume.prod angles) x‖ ≤
      ∫ u in samples, G u ∂volume.prod angles := by
  rw [derivative_average r x]
  refine (norm_integral_le_integral_norm _).trans ?_
  refine integral_mono_of_nonneg (ae_of_all _ fun _ => norm_nonneg _)
    (t.continuousOn.integrableOn_compact samples_compact) ?_
  exact (ae_restrict_mem samples_compact.measurableSet).mono b

/-- Pointwise product rule in operator norm. -/
theorem gradient_mul {f g : X → ℝ} (a : Differentiable ℝ f)
    (b : Differentiable ℝ g) (x : X) :
    ‖fderiv ℝ (fun z => f z * g z) x‖ ≤
      ‖f x‖ * ‖fderiv ℝ g x‖ + ‖g x‖ * ‖fderiv ℝ f x‖ := by
  change ‖fderiv ℝ (f * g) x‖ ≤ _
  rw [fderiv_mul (a x) (b x)]
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul,norm_smul]

/-- Pointwise chain rule in operator norm. -/
theorem gradient_comp {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {f : Y → ℝ} {g : X → Y} (a : Differentiable ℝ f) (b : Differentiable ℝ g) (x : X) :
    ‖fderiv ℝ (fun z => f (g z)) x‖ ≤ ‖fderiv ℝ f (g x)‖ * ‖fderiv ℝ g x‖ := by
  change ‖fderiv ℝ (f ∘ g) x‖ ≤ _
  rw [fderiv_comp x (a _) (b _)]
  exact ContinuousLinearMap.opNorm_comp_le _ _

end Local

end Kernel

end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel
