/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphRelLocalGain

/-! # The shared laboratory law on the radial trajectories -/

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

variable {μ ν : Measure Space} {f g : Space → ℝ}

/-- The finite momentum measure specified by an incident density. -/
def populationLaw (μ : Measure Space) (f : Space → ℝ) :=
  μ.withDensity (fun x => ENNReal.ofReal (f x))

/-- Actual integrable densities always specify finite population measures. -/
theorem Population.law_finite (i : Population μ f) : IsFiniteMeasure (populationLaw μ f) :=
  isFiniteMeasure_withDensity_ofReal i.finite.hasFiniteIntegral

/-- Equivalence of the density formulation and the product of the two
actual incident measures, including non-normalized abundances. -/
theorem count_eq_laws [SFinite ν] (i : Population μ f) (j : Population ν g)
    (k : Space × Space → ℝ) :
    (∫ p, k p ∂(populationLaw μ f).prod (populationLaw ν g)) = count μ ν k f g := by
  rw [populationLaw,populationLaw,prod_withDensity i.meas.ennreal_ofReal j.meas.ennreal_ofReal,
    integral_withDensity_eq_integral_toReal_smul
      (f := fun z : Space × Space => ENNReal.ofReal (f z.1) * ENNReal.ofReal (g z.2))
      ((i.meas.ennreal_ofReal.comp measurable_fst).mul
        (j.meas.ennreal_ofReal.comp measurable_snd))
      (ae_of_all _ fun _ => ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top),
    count]
  apply integral_congr_ae
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae i.nonneg,
    Measure.quasiMeasurePreserving_snd.ae j.nonneg] with p hp hq
  simp only [ENNReal.toReal_mul,ENNReal.toReal_ofReal hp,
    ENNReal.toReal_ofReal hq,smul_eq_mul,pairDensity,mul_comm]

variable {a : Preparation} {c N t : ℝ} (z : Zone a c N)

/-- The two surviving draw densities before the physical linear map. -/
theorem fuel_populations (h : t ∈ Icc (0:ℝ) 10) :
    Population (law a.ht) (fun p => z.u t p / 2) ∧
    Population (law a.ht) (fun p => z.v t p / 2) := by
  have aux (w : Space → ℝ) (m : Measurable w) (b : ∀ p, w p ∈ Icc 0.42 1) :
      Population (law a.ht) (fun p => w p / 2) := by
    refine ⟨m.div_const _,ae_of_all _ (fun p => by linarith only [(b p).1]),
      Integrable.of_bound (m.div_const _).aestronglyMeasurable 1 (ae_of_all _ fun p => ?_)⟩
    rw [Real.norm_eq_abs, abs_le]
    constructor <;> linarith only [(b p).1,(b p).2]
  exact ⟨aux _ (z.d.du t h).1 (z.d.fraction h),
    aux _ (z.d.dv t h).1 (z.d.flip.fraction h)⟩

/-- Test the local physical event against the two actual fuel measures. -/
def reaction (D T : Measure Space) (c q : ℝ) (F : Space × Space → ℝ) :=
  ∫ p, scaledRate c q p * F p ∂D.prod T

/-- From the physical pair back to the two weighted draws. -/
theorem reaction_draw (h : t ∈ Icc (0:ℝ) 10)
    {F : Space × Space → ℝ} (m : Measurable F) :
    reaction (z.deuterons t) (z.tritons t) c (0.01*N) F =
      count (law a.ht) (law a.ht)
        (fun y => scaledRate c (0.01*N) (momenta a.θ y) * F (momenta a.θ y))
        (fun y => z.u t y / 2) (fun y => z.v t y / 2) := by
  obtain ⟨i,j⟩ := fuel_populations z h
  have fin : IsFiniteMeasure (survivors a.ht (z.v t)) := j.law_finite
  have k : Measurable (scaledRate c (0.01*N)) :=
    (scaledRate_bound z.fit _).meas
  rw [reaction,Zone.deuterons,Zone.tritons,survivorLaw,survivorLaw,
    Measure.map_prod_map _ _ (fuelMomentum_measurable _ _) (fuelMomentum_measurable _ _),
    integral_map (f := fun p => scaledRate c (0.01*N) p * F p)
      ((fuelMomentum_measurable _ _).prodMap
      (fuelMomentum_measurable _ _)).aemeasurable (k.mul m).aestronglyMeasurable]
  exact count_eq_laws i j _

/-- Exact identification of the local laboratory law on the homogeneous
trajectory, including both half-density factors and the physical rate scale. -/
theorem reaction_eq (h : t ∈ Icc (0:ℝ) 10)
    {F : Space × Space → ℝ} (m : Measurable F) :
    reaction (z.deuterons t) (z.tritons t) c (0.01*N) F =
      z.eventTest (F ∘ momenta a.θ) t := by
  rw [reaction_draw z h m,count,Zone.eventTest,Burn.spent,← integral_const_mul]
  have pt : 0 < a.θ := by linarith only [a.ht.1]
  apply integral_congr_ae
  filter_upwards with y
  simp only [pairDensity,scaledRate,accepted_momenta c pt,Function.comp_apply]
  ring

end Local

end Kernel

end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel
