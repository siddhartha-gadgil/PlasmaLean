/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedSetupTraceHeat
public import PlasmaLean.Design.CircularMovingGraphRelResolvedSetupMeasure

/-! # A positive energy floor at every launch in the gas -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
open Fields MeasureTheory Set Filter Topology Metric
open Bath.Burn Bath.Burn.Rel
open scoped NNReal ENNReal ContDiff RealInnerProductSpace
open Layer Flight.Species Kernel
namespace Matched.Resolved.Setup
open Mild Rel.Transfer PhotonCost Mollifier
open Rel.Kernel.Local.Reaction (species_ae)
open Mild.Pulse
open LaunchStress
open Average InnerProductSpace
open PlasmaLean.Circular.Construction.Flow.Persist.Burn

variable {τ β c e M w Λ L F : ℝ} {v : Device τ β}
    {x : Zone v.a c 1} {rate : Fin 6 → ℝ → ℝ}
    {S : ℝ → Ray.MatrixField} {θ : Mollifier.Traces v} {J : Gaps θ}
    {W : Set Space} {hi : Rel.Collision.A+7000 ≤ F}
    {b : Family J x e M 10}
    {d : BalancedPulse b W S w Λ L F hi rate} {u : ℝ → Space → Cell}

theorem trace_floor (tr : d.evolution.Traced u) :
    ∀ᵐ z, 21.6 * fraction w (expand Λ (outsideRegion v)) z ≤ totalHeat (u 0 z) := by
  filter_upwards [Every.launch_eq tr,
    RelFiber.curry_ae ENNReal.one_ne_top d.profile.data.total,
    Measure.ae_ae_of_ae_prod d.profile.data.law] with z k j h
  let f := d.profile.data.seed z
  have a : (fun y => launch x e (J.state w Λ (S (w/Λ))) (z,y)) = f.val :=
    (d.profile.data.prepared z).profile.symm
  have eq : ∀ᵐ y ∂Flight.Species.μ, u 0 z y = f.val y := by
    rw [k,← a]
    exact EventuallyEq.trans j h
  have p := d.initial.lower z
  rw [a] at p
  linarith only [p,(trace_window eq).2]

theorem mass_fraction {O : Set Space} (pw : 0 < w) (b : Bornology.IsBounded O) :
    Integrable (fraction w O) ∧ (∫ x, fraction w O x) = volume.real O := by
  have h : Integrable (Function.uncurry fun x y : Space => Mollifier.density w (x-y))
      (volume.prod (volume.restrict O)) := by
    apply (integrable_prod_iff' _).mpr
    · constructor
      · exact ae_of_all _ fun y =>
          ((Mollifier.smooth w).continuous.integrable_of_hasCompactSupport
            (Mollifier.compact pw)).comp_sub_right y
      · apply (integrableOn_const (b.measure_lt_top.ne) (C:=(1:ℝ))).congr
        filter_upwards with y
        simp only [Function.uncurry,Real.norm_eq_abs,
          abs_of_nonneg (Mollifier.nonneg pw _)]
        rw [integral_sub_right_eq_self,Mollifier.probability pw]
    · exact ((Mollifier.smooth w).continuous.comp
        (continuous_fst.sub continuous_snd)).aestronglyMeasurable
  refine ⟨h.integral_prod_left,?_⟩
  unfold fraction mass Mollifier.average
  rw [integral_integral_swap h]
  simp_rw [integral_sub_right_eq_self,Mollifier.probability pw]
  rw [setIntegral_const,smul_eq_mul,mul_one]


theorem scaled_volume {O : Set Space} (p : 0 < Λ) (m : MeasurableSet O) :
    volume.real (expand Λ O) = Λ^3 * volume.real O := by
  have k : MeasurableSet (expand Λ O) := m.preimage (by fun_prop)
  have e : (expand Λ O).indicator (fun _ => (1:ℝ)) =
      fun z => O.indicator (fun _ => (1:ℝ)) (Λ⁻¹ • z) := by
    ext z
    by_cases a : Λ⁻¹ • z ∈ O
    · rw [indicator_of_mem (show z ∈ expand Λ O from a),indicator_of_mem a]
    rw [indicator_of_notMem (show z ∉ expand Λ O from a),indicator_of_notMem a]
  have a := congrArg (fun f : Space → ℝ => ∫ z, f z) e
  rw [integral_indicator_const _ k,volume.integral_comp_inv_smul,dimension,
    integral_indicator_const _ m,abs_of_pos (pow_pos p 3)] at a
  simpa only [smul_eq_mul,mul_one] using a


theorem region_pos (d : BalancedPulse b W S w Λ L F hi rate) :
    0 < volume.real (outsideRegion v) := by
  have i : (inside v).Nonempty := by
    obtain ⟨x,h⟩ := Set.range_nonempty (Forms.torusMap v.pair.R v.pair.z)
    exact ⟨x,(d.initial.protected_core.first h).1⟩
  have j : (outsideRegion v).Nonempty := i.mono (subset_closure.trans v.v.nested)
  exact ENNReal.toReal_pos (v.v.dom.oo.measure_pos volume j).ne'
    (v.v.dom.co.isBounded.subset subset_closure).measure_lt_top.ne

theorem integrated_floor (tr : d.evolution.Traced u) :
    21.6 * volume.real (outsideRegion v) ≤ six_heat u Λ := by
  have b : Bornology.IsBounded (outsideRegion v) :=
    v.v.dom.co.isBounded.subset subset_closure
  obtain ⟨i,e⟩ := mass_fraction d.width (expand_bounded d.length b)
  have j := integral_mono_ae (i.const_mul 21.6) (total_int tr) (trace_floor tr)
  rw [integral_const_mul,e,scaled_volume d.length v.v.dom.oo.measurableSet] at j
  rw [six_heat,le_div_iff₀ (pow_pos d.length 3)]
  linarith only [j]

end Matched.Resolved.Setup
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
