/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelDiscrepancyActualMaxwellConserved

/-! # Charge conservation from the physical kinetic law -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Pulse.Discrepancy.Rays.Maxwell.Actual
open Fields MeasureTheory Set Filter Topology Real Metric Planar
open Flight Flight.Species Rel.Kernel Kernel.Local.Reaction
open Average (Spacetime)
open MaxwellGroup MaxwellGroup.Kirchhoff
open Sample Transport
open scoped RealInnerProductSpace ContDiff ENNReal

variable {t R e : ℝ} {D : Set Space} {m : Fin 6 → ℝ} {rate : Fin 6 → ℝ → ℝ}
    {F Q : Slots ℝ} {G : Slots Space} {ψ : ℝ × Space → ℝ} {init : Space → Cell}

theorem conservation (p : 0 ≤ t) (pm : ∀ i, 0 < m i) (f : FinitePhase t R D F)
    (q : FinitePhase t R D Q) (n : ∀ᵐ x ∂tube t D, densityOf (charges e) R Q x = 0)
    (h : TensorLaw t R D m rate F Q G (fun _ => 1) init)
    (zero : ∀ᵐ x, x ∈ D → integralTest (probe R e) (init x) = 0) :
    Conserved t D (densityOf (charges e) R F) (currentOf m (charges e) R F) := by
  intro ψ c k y o
  have v : ∀ z : ℝ × Space, z.1 ∈ Icc 0 t → ψ z ≠ 0 →
      z.2 ∈ D ∩ Function.support (fun _ => (1:ℝ)) :=
    fun z m j => ⟨by_contra fun b => j (o _ m _ b),one_ne_zero⟩
  obtain ⟨i,w⟩ := h (probe R e) (Kinetic.charge_probe R e) ψ c k y v
  have l (j) := (i j).integral_prod_left
  have s := charge_slice (rate := rate) (G := G) pm f q (c.of_le (by norm_num)) n
  refine ⟨(integrable_finsetSum _ fun j _ => l j).congr s,?_⟩
  have a : (∫ x, integralTest (probe R e) (init x) * ψ (0,x)) = 0 := by
    apply integral_eq_zero_of_ae
    filter_upwards [zero] with x hx
    rw [Pi.zero_apply]
    by_cases m : x ∈ D
    · rw [hx m,zero_mul]
    rw [o 0 (left_mem_Icc.mpr p) x m,mul_zero]
  rw [a,neg_zero] at w
  rw [← integral_congr_ae s,integral_finsetSum _ fun j _ => l j,← w]
  exact Finset.sum_congr rfl fun j _ => (integral_prod _ (i j)).symm

theorem probe_neutral {u : Cell} (n : integralTest (Kinetic.chargeTest e) u = 0)
    (a : Kinetic.Supported R u) : integralTest (probe R e) u = 0 := by
  refine (integral_congr_ae ?_).trans n
  filter_upwards [a] with y hy
  by_cases l : y.2 ∈ closedBall (0:Space) R
  · rw [probe,Kinetic.truncate_eq _ l]
  rw [hy l,zero_mul,zero_mul]

variable {s : Rel.Transfer.Sensors} {P : Parameters} {d : Calibrated}
    {S L : ℝ} {g Z : SpaceSlots}

theorem source_finite (k : IsCompact D) (h : Law S L s P d g Z) (t R : ℝ) :
    FinitePhase t R D (slots Z) := by
  have : IsFiniteMeasure (volume.restrict (sectionSet t D)) :=
    Comparison.section_finite t k
  have : IsFiniteMeasure (volume.restrict (closedBall (0:Space) R)) :=
    isFiniteMeasure_restrict.mpr (isCompact_closedBall _ _).measure_ne_top
  obtain ⟨A,_,b⟩ := h.bound
  intro i
  exact Integrable.of_bound (h.meas i).aestronglyMeasurable A
    (ae_of_all _ fun y => b i y.1 y.2)

theorem source_neutral (h : Law S L s P d g Z)
    (off : ∀ i y p, p ∉ closedBall (0:Space) R → Z i y p = 0)
    (lt : t ≤ S) (e : ℝ) :
    ∀ᵐ x ∂tube t D, densityOf (charges e) R (slots Z) x = 0 := by
  have sub : sectionSet t D ⊆ Pulse.slab S := fun _ hx => Ioo_subset_Ioo_right lt hx.1
  have a := Measure.restrict_mono sub (le_refl (volume : Measure Spacetime))
  filter_upwards [ae_mono a h.eq,ae_mono a h.packed] with x hx z
  let F := fun y : Species.Momentum => Z y.1 x y.2 * charges e y.1
  have i : Integrable F Species.μ := by
    obtain ⟨A,_,b⟩ := h.bound
    have m : Measurable F := measurable_from_prod_countable_right fun j =>
      (h.meas j).of_uncurry_left.mul measurable_const
    refine (integrable_prod_iff m.aestronglyMeasurable).mpr
      ⟨ae_of_all _ fun j => ?_,integrable_count_iff.mpr (hasSum_fintype _).summable⟩
    have y : IntegrableOn (Z j x) (closedBall 0 R) :=
      IntegrableOn.of_bound (isCompact_closedBall _ _).measure_lt_top
        (h.meas j).of_uncurry_left.aestronglyMeasurable A (ae_of_all _ fun p => b j x p)
    refine ((y.integrable_indicator measurableSet_closedBall).mul_const (charges e j)).congr ?_
    filter_upwards with p
    by_cases b₁ : p ∈ closedBall (0:Space) R
    · rw [indicator_of_mem b₁]
    change _ = Z j x p * charges e j
    rw [indicator_of_notMem b₁,off _ _ _ b₁]
  have v : (∫ y, F y ∂Species.μ) = 0 := by
    refine (integral_congr_ae ?_).trans (z.source d e).1
    apply all_species_ae
    intro j
    filter_upwards [hx j] with p hp
    exact congrArg (fun r => r * charges e j) hp
  rw [integral_prod _ i,integral_count] at v
  refine (Finset.sum_congr rfl ?_).trans v
  intro j _
  refine setIntegral_eq_integral_of_forall_compl_eq_zero fun p hp => ?_
  change Z j x p * charges e j = 0
  rw [off _ _ _ hp,zero_mul]

end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Pulse.Discrepancy.Rays.Maxwell.Actual
