/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelEveryEnergy
public import PlasmaLean.Design.CircularMovingGraphRelOperationSources

/-! # Finite energies and nonnegative loss on every time slice -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Pulse
open Fields MeasureTheory Set Filter Topology Metric Flight Flight.Species MaxwellGroup
open Average (Spacetime)
open Rel.Transfer Rel.Kernel.Local.Reaction
open PlasmaLean.Circular.Construction.Flow.Persist.Burn
open scoped NNReal ENNReal RealInnerProductSpace ContDiff
open GraphMetric.Cuts Sample
namespace Every

variable {b : Calibrated} {P : Parameters} {rate : Fin 6 → ℝ → ℝ}
    {L R M e t : ℝ} {g : Fin 6 → Spacetime → Space → ℝ} {x₀ : Total}
    {U : MaxwellGroup.State} {H : Space → Space} {J : ℝ → MaxwellGroup.State}
    {u : ℝ → Space → Cell}

variable (p : Traces b P masses (charges e) rate 10 L R M g x₀ U H J u)

/-- The integrand of the relativistic total energy is bounded on a fixed momentum cap. -/
theorem weight_bound (L : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ y : Species.Momentum, y ∈ allSlots L →
      ‖Collision.H (masses y.1) y.2‖ ≤ C := by
  have k : IsCompact (allSlots L) := isCompact_univ.prod (isCompact_closedBall _ _)
  have v : Continuous (fun y : Species.Momentum => Collision.H (masses y.1) y.2) := by
    have m : Continuous masses := continuous_of_discreteTopology
    unfold Collision.H
    fun_prop
  obtain ⟨C,h⟩ := k.exists_bound_of_continuousOn v.continuousOn
  exact ⟨|C|,abs_nonneg _,fun y hy => (h y hy).trans (le_abs_self _)⟩

include p in
/-- The true moment is an absolutely convergent integral with respect to the
six-species momentum measure. Its spatial density is also integrable. -/
theorem particle_finite (t : ℝ) :
    (∀ x, Integrable (fun y => u t x y * Collision.H (masses y.1) y.2) Species.μ) ∧
    Integrable (fun x => ∫ y, u t x y * Collision.H (masses y.1) y.2 ∂Species.μ) := by
  let f (y : Species.Momentum) := Collision.H (masses y.1) y.2
  let F := (allSlots L).indicator f
  have m : Measurable F :=
    (measurable_from_prod_countable_right (f:=f)
      (fun _ => by unfold f Collision.H; fun_prop)).indicator
        (MeasurableSet.univ.prod measurableSet_closedBall)
  obtain ⟨C,pc,h⟩ := weight_bound L
  have b (y) : ‖F y‖ ≤ C := by
    by_cases l : y ∈ allSlots L
    · rw [show F y = f y from indicator_of_mem l f]
      exact h _ l
    rw [show F y = 0 from indicator_of_notMem l f,norm_zero]
    exact pc
  have eq (x) : (fun y => u t x y * F y) =ᵐ[Species.μ] (fun y => u t x y * f y) := by
    filter_upwards [p.support t x] with y j
    by_cases l : y ∈ allSlots L
    · rw [show F y = f y from indicator_of_mem l f]
    rw [j (fun d => l ⟨mem_univ _,d⟩),zero_mul,zero_mul]
  refine ⟨fun x => ((L1.integrable_coeFn (u t x)).mul_bdd m.aestronglyMeasurable
    (ae_of_all _ b)).congr (eq x),?_⟩
  have j : Integrable (fun x => integralTest F (u t x)) := by
    have a := (integralTest_lip m pc b).continuous.comp_stronglyMeasurable
      (p.meas.comp_measurable ((measurable_const (a:=t)).prodMk measurable_id))
    have k : Integrable ((closedBall (0:Space) R).indicator
        (fun _ => Species.μ.real (allSlots L) * (M*C))) :=
      (integrable_indicator_iff measurableSet_closedBall).mpr
        (integrableOn_const measure_closedBall_lt_top.ne)
    refine k.mono' a.aestronglyMeasurable ?_
    filter_upwards with x
    by_cases l : x ∈ closedBall (0:Space) R
    · rw [indicator_of_mem l]
      exact integralTest_bound (φ:=F) (p.box t x) (p.support t x) (fun y _ => b y)
    rw [indicator_of_notMem l,p.spatial t x l]
    have z : integralTest F 0 = 0 := by
      apply integral_eq_zero_of_ae
      filter_upwards [Lp.coeFn_zero ℝ 1 Species.μ] with y e
      rw [e,Pi.zero_apply,zero_mul]
    rw [z,norm_zero]
  exact j.congr (ae_of_all _ fun x => integral_congr_ae (eq x))

include p in
/-- Actual loss through the controller and radiation is a finite nonnegative
spatial integral at each time, including both endpoints. -/
theorem removed_finite (pm : 0 ≤ M) (t : ℝ) :
    Integrable (fun x => rawLoss b P (u t x)) ∧ 0 ≤ removed b P u t := by
  have a := Operation.cells_of_traces pm p
  have d := Operation.removed_meter (L:=L) (P:=P) b pm
  obtain ⟨F,c,eq⟩ := d.extension
  have j : StronglyMeasurable (fun x => rawLoss b P (u t x)) := by
    have h : (fun x => rawLoss b P (u t x)) = F ∘ u t :=
      funext (fun x => (eq _ (a.packed t x)).symm)
    rw [h]
    exact c.comp_stronglyMeasurable
      (p.meas.comp_measurable ((measurable_const (a:=t)).prodMk measurable_id))
  refine ⟨?_,integral_nonneg (fun x => (d.bound _ (a.packed t x)).1)⟩
  have k : Integrable ((closedBall (0:Space) R).indicator (fun _ => Sensors.limit P)) :=
    (integrable_indicator_iff measurableSet_closedBall).mpr
      (integrableOn_const measure_closedBall_lt_top.ne)
  refine k.mono' j.aestronglyMeasurable ?_
  filter_upwards with x
  by_cases m : x ∈ closedBall (0:Space) R
  · obtain ⟨n,e⟩ := d.bound _ (a.packed t x)
    rw [indicator_of_mem m]
    change ‖Operation.removed b P (u t x)‖ ≤ _
    rw [Real.norm_of_nonneg n]
    exact e
  rw [indicator_of_notMem m,p.spatial t x m,show rawLoss b P 0 = 0 from d.vacuum,norm_zero]


end Every
end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Pulse
