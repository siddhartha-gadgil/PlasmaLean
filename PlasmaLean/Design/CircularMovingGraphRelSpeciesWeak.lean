/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpeciesSupportMild
public import PlasmaLean.Design.CircularMovingGraphRelMildUnique
public import PlasmaLean.Design.CircularMovingGraphRelMildPath
public import TauCeti.Analysis.ODE.Gronwall.Integrable
public import PlasmaLean.Design.CircularMovingGraphMaxwellSmoothReal

/-! # Bounded observations and differentiation of mild solutions -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Flight.Species
open Fields Set MeasureTheory Filter Topology
open scoped ENNReal

open MaxwellGroup


open Metric
open scoped NNReal

open Mild



abbrev Probe := BoundedContinuousFunction Phase ℂ

theorem probe_int (w : Probe) (f : Total) :
    Integrable (fun z => f z • w z) ν := by
  refine ((L1.integrable_coeFn f).norm.mul_const ‖w‖).mono'
    ((Lp.aestronglyMeasurable f).smul w.continuous.aestronglyMeasurable) ?_
  filter_upwards with z
  rw [norm_smul]
  exact mul_le_mul_of_nonneg_left (w.norm_coe_le_norm z) (norm_nonneg _)

def probe (w : Probe) : Total →L[ℝ] ℂ :=
  LinearMap.mkContinuous
    { toFun := fun f => ∫ z, f z • w z ∂ν
      map_add' := by
        intro f g
        rw [← integral_add (probe_int w f) (probe_int w g)]
        apply integral_congr_ae
        filter_upwards [Lp.coeFn_add f g] with z h
        simp only [h,Pi.add_apply,add_smul]
      map_smul' := by
        intro a f
        rw [RingHom.id_apply,← integral_smul]
        apply integral_congr_ae
        filter_upwards [Lp.coeFn_smul a f] with z h
        simp only [h,Pi.smul_apply,smul_eq_mul,mul_smul] }
    ‖w‖ (by
      intro f
      change ‖∫ z, f z • w z ∂ν‖ ≤ _
      rw [L1.norm_eq_integral_norm,mul_comm,← integral_mul_const]
      apply norm_integral_le_of_norm_le ((L1.integrable_coeFn f).norm.mul_const _)
      filter_upwards with z
      rw [norm_smul]
      exact mul_le_mul_of_nonneg_left (w.norm_coe_le_norm z) (norm_nonneg _))

theorem probe_apply (w : Probe) (f : Total) :
    probe w f = ∫ z, f z • w z ∂ν := rfl

variable (m q : Fin 6 → ℝ) (pm : ∀ i, 0 < m i) (D H : Field)

theorem probe_transport (w : Probe) (f : Total) (s t : ℝ) :
    probe w (transport m q pm D H 1 s t f) =
      ∫ z, f z • w (run m q pm D H s t z) ∂ν := by
  have h := preserves m q pm D H s t
  have d := (probe_int w (transport m q pm D H 1 s t f)).aestronglyMeasurable
  conv at d => arg 2; rw [← h.map_eq]
  have a := integral_map h.measurable.aemeasurable d
  rw [h.map_eq] at a
  refine a.trans ?_
  apply integral_congr_ae
  filter_upwards [h.quasiMeasurePreserving.ae (transport_ae m q pm D H 1 s t f)] with z e
  simp only [e,Function.comp_apply]
  simp only [run,Prod.mk.eta,Driver.compose,Driver.start]

theorem probe_derivative (w j : ℝ → Probe)
    (test : ∀ s z t, HasDerivAt (fun u => w u (run m q pm D H s u z))
      (j t (run m q pm D H s t z)) t)
    {C : ℝ} (bound : ∀ t z, ‖j t z‖ ≤ C) (s t : ℝ) (f : Total) :
    HasDerivAt (fun u => probe (w u) (transport m q pm D H 1 s u f))
      (probe (j t) (transport m q pm D H 1 s t f)) t := by
  simp_rw [probe_transport]
  have c (u : ℝ) : Continuous (run m q pm D H s u) :=
    (joint m q pm D H).comp (show Continuous (fun z : Phase => (s,u,z)) by fun_prop)
  have i (a : Probe) (u : ℝ) : Integrable (fun z => f z • a (run m q pm D H s u z)) ν := by
    refine ((L1.integrable_coeFn f).norm.mul_const ‖a‖).mono'
      ((Lp.aestronglyMeasurable f).smul (a.continuous.comp (c u)).aestronglyMeasurable) ?_
    filter_upwards with z
    rw [norm_smul]
    exact mul_le_mul_of_nonneg_left (a.norm_coe_le_norm _) (norm_nonneg _)
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := fun u z => f z • w u (run m q pm D H s u z))
    (F' := fun u z => f z • j u (run m q pm D H s u z)) univ_mem
    (Eventually.of_forall fun r => (i (w r) r).aestronglyMeasurable) (i _ _)
    (i _ _).aestronglyMeasurable ?_ ((L1.integrable_coeFn f).norm.mul_const C) ?_).2
  · filter_upwards with z r _
    rw [norm_smul]
    exact mul_le_mul_of_nonneg_left (bound _ _) (norm_nonneg _)
  exact Eventually.of_forall fun z r _ => (test s z r).const_smul (f z)
