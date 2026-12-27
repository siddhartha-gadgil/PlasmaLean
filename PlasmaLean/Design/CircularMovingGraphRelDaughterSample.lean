/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphRelDaughterSource

/-! # Compact integration formula for smooth product regularizations -/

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

/-- The fixed compact incident box used for both fuel windows. -/
def incomingBox : Set (Space × Space) := closedBall 0 62000

/-- Closed support suffices here since the actual incident windows are strict. -/
theorem box_compact : IsCompact incomingBox := isCompact_closedBall _ _

/-- All rate-weighted incident pairs are cut to this box before changing variables. -/
theorem pair_support (c q : ℝ) (f g : Space → ℝ) :
    Function.support (pairDensity (scaledRate c q) f g) ⊆ incomingBox := by
  intro x hx
  have a : accepted c x ≠ 0 := by
    intro e
    apply hx
    simp [pairDensity,scaledRate,e]
  exact mem_closedBall_zero_iff.mpr (accepted_cap a).le

/-- The angular average written in an ambient vector space. -/
def angles : Measure Space := isotropic.map (fun d : Direction => (d : Space))

/-- The ambient representation still has mass one and is concentrated on the sphere. -/
instance angles_probability : IsProbabilityMeasure angles := by
  constructor
  rw [angles,Measure.map_apply measurable_subtypeVal MeasurableSet.univ,
    preimage_univ,measure_univ]

/-- Restricting the angular law to the unit sphere changes nothing. -/
theorem angles_sphere : angles.restrict Direction = angles := by
  refine Measure.restrict_eq_self_of_ae_mem ?_
  rw [angles,ae_map_iff measurable_subtypeVal.aemeasurable
    (show MeasurableSet {d | d ∈ Direction} from (isCompact_sphere _ _).measurableSet)]
  exact ae_of_all _ fun d => d.property

/-- Integration variables are the incoming centre momentum and the emission direction. -/
def samples := centreCap ×ˢ Direction

/-- A fixed compact integration set works for each laboratory momentum. -/
theorem samples_compact : IsCompact samples :=
  centreCap_compact.prod (isCompact_sphere _ _)

/-- The compact ambient integral exactly agrees with the restricted centre
and spherical angular average in physical variables. -/
theorem sample_integral {F : Space × Space → ℝ} (c : Continuous F) :
    (∫ z in samples, F z ∂volume.prod angles) =
      ∫ l in centreCap, ∫ d : Direction, F (l,d) ∂isotropic := by
  have t : IntegrableOn F samples (volume.prod angles) :=
    c.continuousOn.integrableOn_compact samples_compact
  rw [IntegrableOn,samples,← Measure.prod_restrict,angles_sphere] at t
  rw [samples,← Measure.prod_restrict,angles_sphere,integral_prod _ t]
  refine integral_congr_ae (ae_of_all _ fun l => ?_)
  exact integral_map measurable_subtypeVal.aemeasurable
    (c.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable

open Collision

namespace ProductChart

variable {out : Space × Space → Direction → Space} (a : ProductChart out)

/-- The inverse coordinates of an active pair are always in the sample cap. -/
theorem sample_mem {d : Space} {z : Space × Space}
    (h : a.backward d z ∈ incomingBox) : z.2 ∈ centreCap := by
  refine ⟨a.backward d z,h,?_⟩
  simp [backward,toCenter_toLab]

/-- Ambient integrand for observables of the product momentum. -/
def sample (W : Space × Space → ℝ) (y : Space) (z : Space × Space) :=
  a.lift W z.2 (y,z.1)

/-- Restriction of a continuous family to a fixed output momentum. -/
theorem sample_slice {E : Type} [TopologicalSpace E] {F : Space → Space × Space → E}
    (s : Continuous (Function.uncurry F)) (y : Space) :
    Continuous (fun z : Space × Space => F z.2 (y,z.1)) :=
  s.comp (continuous_snd.prodMk ((continuous_const (y := y)).prodMk continuous_fst))

/-- Regularity in the integration variables at each fixed output momentum. -/
theorem sample_continuous {W : Space × Space → ℝ} (t : Continuous W) (y : Space) :
    Continuous (a.sample W y) := by
  exact (sample_slice a.smooth_jac.continuous y).mul
    (t.comp (sample_slice a.smooth_backward.continuous y))

/-- The explicit gain is a compact parametric integral. -/
theorem sample_eq {W : Space × Space → ℝ} (t : Continuous W)
    (h : Function.support W ⊆ incomingBox) (y : Space) :
    a.marginal W y = ∫ z in samples, a.sample W y z ∂volume.prod angles := by
  rw [sample_integral (a.sample_continuous t y)]
  symm
  apply setIntegral_eq_integral_of_forall_compl_eq_zero
  intro l hl
  refine integral_eq_zero_of_ae (ae_of_all _ fun d => ?_)
  have e : W (a.backward d (y,l)) = 0 := by
    by_contra nz
    exact hl (a.sample_mem (h nz))
  simp [sample,lift,e]

end ProductChart

end Local

end Kernel

end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel
