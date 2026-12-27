/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphMomentLaw

/-! # Maxwellian velocity deficits and retained moments on every interior subvolume -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Flights
open Set Filter Topology Fields MeasureTheory
open scoped ENNReal

/-- Both number and squared-speed moments of the surviving population.
The reference measure is uniform in space. A measurable upper bound on
loss gives a lower bound on the true surviving population. -/
structure MomentFloors (β δ : ℝ) (S : Set Space) (p : Space → Space → ℝ) : Prop where
  total : ∀ en, velocityLaw β en univ ≠ ⊤ ∧ 0 < (velocityLaw β en).real univ
  pointwise : ∀ en, ∀ x ∈ S,
    let μ := velocityLaw β en
    (∫ v, p x v ∂μ) < δ * μ.real univ ∧
    (1-δ) * μ.real univ < ∫ v, (1 - p x v) ∂μ
  subvolume : ∀ en, ∀ D : Set Space, D ⊆ S → MeasurableSet D → volume D ≠ ⊤ →
    let μ := velocityLaw β en
    (∫ x in D, ∫ v, p x v ∂μ) ≤ volume.real D * (δ * μ.real univ) ∧
    volume.real D * ((1-δ) * μ.real univ) ≤ ∫ x in D, ∫ v, (1 - p x v) ∂μ

variable {μ : Measure Space} [IsFiniteMeasure μ] {p : Space → Space → ℝ}

private theorem prob_integrable (mp : Measurable (Function.uncurry p))
    (bd : ∀ x v, p x v ∈ Icc (0:ℝ) 1) (x : Space) : Integrable (p x) μ := by
  have m : Measurable (p x) := mp.comp (measurable_const.prodMk measurable_id)
  apply Integrable.mono' (integrable_const (1:ℝ)) m.aestronglyMeasurable
  exact ae_of_all _ fun v => by rw [Real.norm_eq_abs,abs_of_nonneg (bd x v).1]; exact (bd x v).2

private theorem prob_integrable_on (mp : Measurable (Function.uncurry p))
    (bd : ∀ x v, p x v ∈ Icc (0:ℝ) 1) {D : Set Space} (fin : volume D ≠ ⊤) :
    IntegrableOn (fun x => ∫ v, p x v ∂μ) D := by
  have m : StronglyMeasurable (fun x => ∫ v, p x v ∂μ) :=
    mp.stronglyMeasurable.integral_prod_right
  apply Integrable.mono' (integrableOn_const (C := μ.real univ) fin) m.aestronglyMeasurable
  apply ae_of_all
  intro x
  refine (norm_integral_le_integral_norm _).trans ?_
  have le := integral_mono (prob_integrable (μ := μ) mp bd x).norm
    (integrable_const (1:ℝ)) (fun v => by
      change ‖p x v‖ ≤ 1
      rw [Real.norm_eq_abs,abs_of_nonneg (bd x v).1]
      exact (bd x v).2)
  simpa only [integral_const,smul_eq_mul,mul_one] using le

private theorem deficit {δ V : ℝ} (pd : 0 < δ)
    (tail : μ.real {v | V < ‖v‖} < δ / 2 * μ.real univ)
    (mp : Measurable (Function.uncurry p)) (bd : ∀ x v, p x v ∈ Icc (0:ℝ) 1)
    (x : Space) (small : ∀ v, ‖v‖ ≤ V → p x v ≤ δ/2) :
    (∫ v, p x v ∂μ) < δ * μ.real univ ∧
    (1-δ) * μ.real univ < ∫ v, (1 - p x v) ∂μ := by
  let E := {v : Space | V < ‖v‖}
  have me : MeasurableSet E := (isOpen_lt continuous_const continuous_norm).measurableSet
  have ip := prob_integrable (μ := μ) mp bd x
  have it := (integrable_const (μ := μ) (1:ℝ)).indicator me
  have h : (∫ v, p x v ∂μ) ≤ ∫ v, δ/2 + E.indicator (fun _ => (1:ℝ)) v ∂μ := by
    apply integral_mono ip ((integrable_const _).add it)
    intro v
    change p x v ≤ δ/2 + E.indicator (fun _ => (1:ℝ)) v
    by_cases g : v ∈ E
    · rw [indicator_of_mem g]
      exact (bd x v).2.trans (le_add_of_nonneg_left (half_pos pd).le)
    · rw [indicator_of_notMem g,add_zero]
      exact small v (le_of_not_gt g)
  rw [integral_add (integrable_const _) it,integral_const,integral_indicator_const _ me,
    smul_eq_mul,smul_eq_mul,mul_one] at h
  change μ.real E < _ at tail
  rw [integral_sub (integrable_const _) ip,integral_const,smul_eq_mul,mul_one]
  constructor <;> linarith

/-- Fix the common speed cutoff before choosing the protected set and
the measurable loss probability or upper envelope on the flight tree. -/
theorem flight_moments {β δ : ℝ} (pb : 0 < β) (pd : 0 < δ) :
    ∃ V : ℝ, 0 < V ∧ ∀ {S : Set Space} (p : Space → Space → ℝ),
      Measurable (Function.uncurry p) → (∀ x v, p x v ∈ Icc (0:ℝ) 1) →
      (∀ x ∈ S, ∀ v, ‖v‖ ≤ V → p x v ≤ δ/2) → MomentFloors β δ S p := by
  obtain ⟨V,pv,tails⟩ := velocity_tail pb (half_pos pd)
  refine ⟨V,pv,?_⟩
  intro S p mp bd small
  have fin (en : Bool) : IsFiniteMeasure (velocityLaw β en) :=
    ⟨lt_top_iff_ne_top.mpr (velocity_total pb en).1⟩
  refine ⟨velocity_total pb,fun en x hx => deficit pd (tails en) mp bd x (small x hx),?_⟩
  intro en D inc md fd μ
  have pnt (x) (hx : x ∈ D) := deficit pd (tails en) mp bd x (small x (inc hx))
  have ms : Measurable (Function.uncurry (fun x v => 1 - p x v)) := measurable_const.sub mp
  have bs (x v) : 1 - p x v ∈ Icc (0:ℝ) 1 :=
    ⟨sub_nonneg.mpr (bd x v).2,sub_le_self _ (bd x v).1⟩
  constructor
  · rw [← smul_eq_mul,← setIntegral_const]
    exact setIntegral_mono_on (prob_integrable_on mp bd fd) (integrableOn_const fd) md
      (fun x hx => (pnt x hx).1.le)
  · rw [← smul_eq_mul,← setIntegral_const]
    exact setIntegral_mono_on (integrableOn_const fd) (prob_integrable_on ms bs fd) md
      (fun x hx => (pnt x hx).2.le)

end PlasmaLean.Circular.Construction.Flow.Persist.Flights
