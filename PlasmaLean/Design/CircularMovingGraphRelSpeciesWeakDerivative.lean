/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpeciesWeak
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



variable {t ρ T : ℝ} {F : ℝ → Total → Total} {K : ℝ≥0} {x₀ : Total} {f : ℝ → Total}
  {U : ℝ → ℝ → Total →ₗᵢ[ℝ] Total}

theorem evolution_deriv (r : Streaming U) (g : Gain F K T)
    (a : Solves U ρ F x₀ T f) (ht : t ∈ Ioo 0 T) :
    HasDerivAt (fun s => carry U ρ s 0 (f s)) (carry U ρ t 0 (F t (f t))) t := by
  let y := fun s => carry U ρ s 0 (f s)
  let G := moving U ρ F
  have e := a.path g r
  have c : Continuous (fun s => G s (y s)) := (g.moving r ρ).along e.cont
  have d := ((intervalIntegral.integral_hasDerivAt_right
    (c.intervalIntegrable (μ:=volume) 0 t) c.stronglyMeasurable.stronglyMeasurableAtFilter
    c.continuousAt).const_add x₀)
  have j : G t (y t) = carry U ρ t 0 (F t (f t)) := by
    unfold G y moving
    rw [r.carry_chain,r.carry_unit]
  change HasDerivAt y _ _
  rw [← j]
  apply d.congr_of_eventuallyEq
  filter_upwards [Icc_mem_nhds ht.1 ht.2] with s h
  exact e.equation s h

theorem test_product {A : ℝ → Total →L[ℝ] ℂ} (c : Continuous (fun z : ℝ × Total => A z.1 z.2))
    {y : ℝ → Total} {v : Total} (d : HasDerivAt y v t)
    {b : ℂ} (a : HasDerivAt (fun s => A s (y t)) b t) :
    HasDerivAt (fun s => A s (y s)) (A t v + b) t := by
  rw [hasDerivAt_iff_tendsto_slope] at *
  have h : Tendsto (fun s => A s (_root_.slope y t s)) (𝓝[≠] t) (𝓝 (A t v)) :=
    c.continuousAt.tendsto.comp (tendsto_nhdsWithin_of_tendsto_nhds
      (show Tendsto (fun s : ℝ => s) (𝓝 t) (𝓝 t) from tendsto_id) |>.prodMk_nhds d)
  refine (h.add a).congr' (Eventually.of_forall fun s => ?_)
  simp only [slope_def_module,map_smul,map_sub,← smul_add,sub_add_sub_cancel]

structure RegularProbe (w : ℝ → Probe) : Prop where
  bound : ∃ C : ℝ, ∀ t z, ‖w t z‖ ≤ C
  time : ∀ z, Continuous (fun t => w t z)

theorem RegularProbe.joint {w : ℝ → Probe} (r : RegularProbe w) :
    Continuous (fun z : ℝ × Total => probe (w z.1) z.2) := by
  obtain ⟨C,c⟩ := r.bound
  rw [continuous_iff_continuousAt]
  intro z
  have j : Tendsto (fun y : ℝ × Total => probe (w y.1) z.2) (𝓝 z)
      (𝓝 (probe (w z.1) z.2)) := by
    simp_rw [probe_apply]
    refine tendsto_integral_filter_of_dominated_convergence _
      (Eventually.of_forall fun y => (probe_int (w y.1) z.2).aestronglyMeasurable)
      ?_ ((L1.integrable_coeFn z.2).norm.mul_const C) ?_
    · filter_upwards with y
      filter_upwards with x
      rw [norm_smul]
      exact mul_le_mul_of_nonneg_left (c _ _) (norm_nonneg _)
    filter_upwards with x
    exact (((r.time x).comp continuous_fst).tendsto z).const_smul _
  refine j.congr_dist ?_
  have h : Tendsto (fun y : ℝ × Total => C * ‖z.2 - y.2‖) (𝓝 z) (𝓝 0) := by
    simpa using (((continuous_const (y:=z.2)).sub continuous_snd).norm.const_mul C).tendsto z
  refine squeeze_zero (fun _ => dist_nonneg) (fun y => ?_) h
  rw [dist_eq_norm,← map_sub,probe_apply,L1.norm_eq_integral_norm,mul_comm,← integral_mul_const]
  apply norm_integral_le_of_norm_le ((L1.integrable_coeFn _).norm.mul_const C)
  filter_upwards with x
  rw [norm_smul]
  exact mul_le_mul_of_nonneg_left (c _ _) (norm_nonneg _)

variable (m q : Fin 6 → ℝ) (pm : ∀ i, 0 < m i) (D H : Field)
  {w j : ℝ → Probe}

theorem measured_deriv (g : Gain F K T)
    (a : Solves (transport m q pm D H 1) ρ F x₀ T f) (ht : t ∈ Ioo 0 T)
    (rw' : RegularProbe w) (rj : RegularProbe j)
    (test : ∀ s z t, HasDerivAt (fun u => w u (run m q pm D H s u z))
      (j t (run m q pm D H s t z)) t) :
    HasDerivAt (fun s => probe (w s) (f s))
      (probe (w t) (F t (f t)) + probe (j t) (f t) - ρ • probe (w t) (f t)) t := by
  let U := transport m q pm D H 1
  have r := streaming m q pm D H
  let y := fun s => carry U ρ s 0 (f s)
  let A := fun s => (probe (w s)).comp (carry U ρ 0 s)
  have c : Continuous (fun z : ℝ × Total => A z.1 z.2) :=
    rw'.joint.comp (continuous_fst.prodMk ((r.carry_cont ρ).comp
      (continuous_const.prodMk (continuous_fst.prodMk continuous_snd))))
  have d : HasDerivAt (WaveZone.survival ρ · 0)
      (-ρ * WaveZone.survival ρ t 0) t := by
    simpa [WaveZone.survival,mul_comm] using
      ((((hasDerivAt_id' t).const_sub 0).const_mul ρ).exp)
  obtain ⟨C,hC⟩ := rj.bound
  have u := d.smul (probe_derivative m q pm D H w j test hC 0 t (y t))
  have e (v : Probe) (s : ℝ) :
      WaveZone.survival ρ s 0 • probe v (U 0 s (y t)) =
      probe v (carry U ρ 0 s (y t)) := by rw [carried,map_smul]
  have h : HasDerivAt (fun s => A s (y t))
      (probe (j t) (carry U ρ 0 t (y t)) + -ρ • probe (w t) (carry U ρ 0 t (y t))) t := by
    rw [← e,← e,smul_smul]
    apply u.congr_of_eventuallyEq
    exact Eventually.of_forall fun s => (e (w s) s).symm
  have z := test_product c (evolution_deriv r g a ht) h
  simpa only [A,ContinuousLinearMap.comp_apply,y,U,r.carry_chain,r.carry_unit,
    neg_smul,← add_assoc,sub_eq_add_neg] using z

theorem weak_identity (g : Gain F K T)
    (a : Solves (transport m q pm D H 1) ρ F x₀ T f) (ht : t ∈ Icc 0 T)
    (rw' : RegularProbe w) (rj : RegularProbe j)
    (test : ∀ s z t, HasDerivAt (fun u => w u (run m q pm D H s u z))
      (j t (run m q pm D H s t z)) t) :
    probe (w t) (f t) = probe (w 0) x₀ +
      ∫ s in (0:ℝ)..t, probe (w s) (F s (f s)) + probe (j s) (f s) - ρ • probe (w s) (f s) := by
  have l := rw'.joint.comp (continuous_id.prodMk a.cont)
  have c := ((rw'.joint.comp (continuous_id.prodMk (g.along a.cont))).add
    (rj.joint.comp (continuous_id.prodMk a.cont))).sub (l.const_smul ρ)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht.1
    (f := fun s => probe (w s) (f s)) l.continuousOn
    (fun r hr => measured_deriv m q pm D H g a ⟨hr.1,hr.2.trans_le ht.2⟩ rw' rj test)
    (c.intervalIntegrable ..),a.initial (streaming m q pm D H) (ht.1.trans ht.2),add_sub_cancel]
