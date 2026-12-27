/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphRelDaughterVariation
public import PlasmaLean.Design.CircularMovingGraphRelSpecies
public import PlasmaLean.Design.CircularMovingGraphRelMildClip

/-! # Momentum fiber norm identities for species selection -/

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

namespace Reaction

open Flight.Species
open scoped ENNReal

/-- The six-species momentum fiber in the order D, T, electron, slow helium,
fast helium and neutron. -/
abbrev Fiber (p : ℝ≥0∞) := Lp ℝ p Flight.Species.μ

/-- The momentum measure on the fixed incoming window. -/
def cap : Measure Space := volume.restrict fuelBox

/-- Finiteness of this fixed measure is independent of the evolving phase bound. -/
instance cap_finite : IsFiniteMeasure cap :=
  isFiniteMeasure_restrict.mpr (isCompact_closedBall _ _).measure_lt_top.ne

/-- The momentum window is a restriction of actual Lebesgue volume. -/
theorem cap_le : cap ≤ volume := Measure.restrict_le_self

/-- The kernel multiplier is nonnegative. The ceiling A controls just the
two fuels, which have no gains from the reaction. -/
structure Parameters where
  c : ℝ
  q : ℝ
  A : ℝ
  hc : c ∈ Icc (52000:ℝ) 52002
  hq : 0 ≤ q
  hA : 0 ≤ A

/-- Restrict an almost-everywhere assertion to one named species, losing
no species in a null set of indices. -/
theorem species_ae {P : Flight.Species.Momentum → Prop}
    (h : ∀ᵐ z ∂Flight.Species.μ, P z) (i : Fin 6) : ∀ᵐ x, P (i,x) :=
  Measure.ae_count_iff.mp (Measure.ae_ae_of_ae_prod h) i

/-- Conversely, each species can have its own negligible set in momentum. -/
theorem all_species_ae {P : Flight.Species.Momentum → Prop}
    (h : ∀ i, ∀ᵐ x, P (i,x)) : ∀ᵐ z ∂Flight.Species.μ, P z := by
  have a : ∀ᵐ x, ∀ i, P (i,x) := ae_all_iff.mpr h
  exact (Measure.quasiMeasurePreserving_snd.ae a).mono fun z hz => hz z.1

/-- A nonnegative species integral is controlled by the whole fiber integral. -/
theorem component_le {F : Flight.Species.Momentum → ℝ} (h : Integrable F Flight.Species.μ)
    (p : ∀ z, 0 ≤ F z) (i : Fin 6) :
    (∫ x, F (i,x) ∂cap) ≤ ∫ z, F z ∂Flight.Species.μ := by
  have k := Measure.ae_count_iff.mp h.prod_right_ae i
  refine (integral_mono_measure cap_le (ae_of_all _ fun x => p (i,x)) k).trans ?_
  rw [integral_prod _ h,integral_count]
  exact Finset.single_le_sum (f := fun j => ∫ x, F (j,x))
    (fun j _ => integral_nonneg fun x => p (j,x)) (Finset.mem_univ i)

/-- The L¹ norm of the chosen representative of a fiber. -/
theorem fiber_one (u : Fiber 1) : ‖u‖ = ∫ z, ‖u z‖ ∂Flight.Species.μ := by
  have t := (Lp.stronglyMeasurable u).aestronglyMeasurable (μ := Flight.Species.μ)
  rw [Lp.norm_def,eLpNorm_one_eq_lintegral_eNorm t,integral_norm_eq_lintegral_eNorm t]

/-- The square of the L² norm of the chosen representative. -/
theorem fiber_two (u : Fiber 2) : ‖u‖ ^ 2 = ∫ z, u z ^ 2 ∂Flight.Species.μ := by
  rw [← real_inner_self_eq_norm_sq,L2.inner_def]
  simp only [Real.inner_apply,pow_two]

/-- Clipped input slice, evaluated only under the fixed incoming measure. -/
def feed {p : ℝ≥0∞} (P : Parameters) (u : Fiber p) (i : Fin 6) (x : Space) :=
  Mild.clip P.A u (i,x)

variable {p : ℝ≥0∞} (P : Parameters)

/-- The two fuels are selected from the clipped fiber by measurable coordinate maps. -/
theorem feed_meas (u : Fiber p) (i : Fin 6) : Measurable (feed P u i) :=
  (Lp.stronglyMeasurable (Mild.clip P.A u)).measurable.comp
    (measurable_const.prodMk measurable_id)

/-- Every selected species lies in the same clipped box. -/
theorem feed_box (u : Fiber p) (i : Fin 6) :
    ∀ᵐ x ∂cap, feed P u i x ∈ Icc (0:ℝ) P.A :=
  ae_restrict_of_ae (species_ae (Mild.clip_box P.hA u) i)

/-- A finite weight suitable for either reaction channel. -/
theorem feed_weight (u : Fiber p) (i : Fin 6) : Weight cap (feed P u i) := by
  have m := feed_meas P u i
  have b := feed_box P u i
  refine ⟨m,b.mono fun _ h => h.1,
    memLp_one_iff_integrable.mp (memLp_of_bounded b m.aestronglyMeasurable 1),P.A,P.hA,?_⟩
  exact b.mono fun _ h => (Real.norm_of_nonneg h.1).le.trans h.2

/-- There is no clipping on an already admissible box. -/
theorem feed_fixed {u : Fiber p} {M : ℝ} (h : Mild.Box M u) (b : M ≤ P.A)
    (i : Fin 6) : feed P u i = fun x => u (i,x) := by
  unfold feed
  rw [(h.mono b).fix]

/-- Uniform cap mass of each incident population. -/
theorem feed_mass (u : Fiber p) (i : Fin 6) :
    normOne cap (feed P u i) ≤ cap.real univ * P.A := by
  rw [← smul_eq_mul,← integral_const]
  exact integral_mono_of_nonneg (ae_of_all _ fun _ => norm_nonneg _) (integrable_const _)
    ((feed_box P u i).mono fun _ h => (Real.norm_of_nonneg h.1).le.trans h.2)

/-- Uniform squared norm on the incident cap. -/
theorem feed_square (u : Fiber p) (i : Fin 6) :
    (∫ x, feed P u i x ^ 2 ∂cap) ≤ cap.real univ * P.A ^ 2 := by
  rw [← smul_eq_mul,← integral_const]
  exact integral_mono_of_nonneg (ae_of_all _ fun _ => sq_nonneg _) (integrable_const _)
    ((feed_box P u i).mono fun _ h => pow_le_pow_left₀ h.1 h.2 2)

/-- The clipped fiber restriction does not increase L¹ distance. -/
theorem feed_one (u v : Fiber 1) (i : Fin 6) :
    normOne cap (feed P u i - feed P v i) ≤ ‖u-v‖ := by
  let a := Mild.clip P.A u
  let b := Mild.clip P.A v
  have h : ‖a-b‖ ≤ ‖u-v‖ := by
    simpa using (Mild.clip_lip P.A).norm_sub_le u v
  rw [fiber_one] at h
  have t := (memLp_one_iff_integrable.mp (Lp.memLp (a-b))).norm
  refine le_trans ?_ ((component_le t (fun _ => norm_nonneg _) i).trans h)
  refine le_of_eq (integral_congr_ae ?_)
  filter_upwards [ae_restrict_of_ae (species_ae (Lp.coeFn_sub a b) i)] with x e
  exact (congrArg norm e).symm

/-- The same cap restriction does not increase squared L² distance. -/
theorem feed_two (u v : Fiber 2) (i : Fin 6) :
    (∫ x, (feed P u i x - feed P v i x)^2 ∂cap) ≤ ‖u-v‖ ^ 2 := by
  let a := Mild.clip P.A u
  let b := Mild.clip P.A v
  have h : ‖a-b‖ ≤ ‖u-v‖ := by
    simpa using (Mild.clip_lip P.A).norm_sub_le u v
  have k := pow_le_pow_left₀ (norm_nonneg _) h 2
  rw [fiber_two] at k
  have t := (Lp.memLp (a-b)).integrable_sq
  refine le_trans ?_ ((component_le t (fun _ => sq_nonneg _) i).trans k)
  refine le_of_eq (integral_congr_ae ?_)
  filter_upwards [ae_restrict_of_ae (species_ae (Lp.coeFn_sub a b) i)] with x e
  exact (congrArg (fun y : ℝ => y ^ 2) e).symm

end Reaction

end Local

end Kernel

end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel
