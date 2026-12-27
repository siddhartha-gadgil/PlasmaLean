/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelLaunchTori
public import PlasmaLean.Design.CircularMovingGraphRelKineticWall

/-! # Two-cell launch for the six-species kinetic evolution -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Flight.Species
open Fields Set MeasureTheory Filter Topology Metric Mild
open scoped ENNReal

open Kernel Real
open PlasmaLean.Circular.Construction.Flow.Persist.Burn


open GraphMetric

variable {a : Preparation} {c N : ℝ} (z : Zone a c N)

theorem initial_finite (i : Fin 6) : IsFiniteMeasure (initialLaw z i) := by
  have h : (0:ℝ) ∈ Icc 0 10 := by simp
  fin_cases i
  · exact survivorLaw_finite a.ht _ (z.d.du _ h).1 (z.d.fraction h)
  · exact survivorLaw_finite a.ht _ (z.d.dv _ h).1 (z.d.flip.fraction h)
  · change IsFiniteMeasure (z.electronFlow 0)
    rw [z.electronFlow_eq h,Zone.electrons]
    infer_instance
  · change IsFiniteMeasure (z.slow 0)
    unfold Zone.slow
    have e : z.control.ash 0 = 0 := by
      change z.s.burn 0 - z.s.fast 0 = 0
      rw [z.s.zb,z.s.zf,sub_zero]
    rw [e,ENNReal.ofReal_zero,zero_smul]
    infer_instance
  · exact (populations z.d).1.2.1 0
  · exact (populations z.d).2.2.1 0

def momentumMeasure (w : Space → ℝ) : Measure Space :=
  volume.withDensity fun y => ENNReal.ofReal (w y)

theorem dist_measure {d : ℝ} (hd : 0 ≤ d) (i : Fin 6) :
    momentumMeasure (fun p => distribution z d (i,p)) = ENNReal.ofReal d • initialLaw z i := by
  have := initial_finite z i
  have c : Continuous (fun p => distribution z d (i,p)) :=
    (dist_cont _ _).comp (continuous_const.prodMk continuous_id)
  have k : HasCompactSupport (fun p => distribution z d (i,p)) :=
    (packets z i).k.mul_left
  have j := c.integrable_of_hasCompactSupport k (μ := volume)
  ext s h
  have e := dist_eval z d i (s.indicator (fun _ => (1:ℝ))) (measurable_const.indicator h)
  simp only [mul_one,integral_indicator h, setIntegral_const,
    smul_eq_mul] at e
  have id : (fun x => distribution z d (i,x) * s.indicator (fun _ => (1:ℝ)) x) =
      s.indicator (fun x => distribution z d (i,x)) := by
    ext x; by_cases j : x ∈ s <;> simp [j]
  rw [id,integral_indicator h] at e
  rw [momentumMeasure,withDensity_apply _ h,← ofReal_integral_eq_lintegral_ofReal
    j.integrableOn (ae_of_all _ (fun x => mul_nonneg hd ((packets z i).p x))),e,
    ENNReal.ofReal_mul hd,measureReal_def,ENNReal.ofReal_toReal (measure_ne_top _ _)]
  rfl

theorem si_charge (i : Fin 4) :
    charges 1.602176634e-19 (i.castLE (by norm_num : 4 ≤ 6)) = Cuts.SI.charge i := by
  fin_cases i <;> norm_num [charges,Cuts.SI.charge]

theorem si_rest (i : Fin 4) :
    masses (i.castLE (by norm_num : 4 ≤ 6)) = Cuts.SI.rest i := by
  fin_cases i <;> rfl

theorem si_law (i : Fin 4) :
    initialLaw z (i.castLE (by norm_num : 4 ≤ 6)) =
      Cuts.SI.population z (t:=0) (by constructor <;> norm_num) i := by
  have h : (0:ℝ) ∈ Icc 0 10 := by simp
  fin_cases i <;> simp [initialLaw,Cuts.SI.population,z.electronFlow_eq h]

def Samples (w : Total) (x : Space) (d : ℝ) :=
  ∀ i, momentumMeasure (fun p => w (x,i,p)) = ENNReal.ofReal d • initialLaw z i

theorem samples_of_ae {w : Total} {x : Space} {d : ℝ} (hd : 0 ≤ d)
    (h : ∀ᵐ y ∂μ, w (x,y) = distribution z d y) : Samples z w x d := by
  intro i
  rw [← dist_measure z hd]
  have e := Measure.ae_count_iff.mp (Measure.ae_ae_of_ae_prod h) i
  exact withDensity_congr_ae (e.mono (fun _ b => congrArg ENNReal.ofReal b))

variable {u : Zone a c 1} {v : Zone a c 0.9} {A O : Set Space} {d L : ℝ} {w : Total}

theorem Agrees.profile (h : Agrees u v A O d L w) (hd : 0 ≤ d) :
    ∀ᵐ x, (Dilation.back L x ∈ A → Samples u w x d) ∧
      (Dilation.back L x ∈ O \ A → Samples v w x (d*0.9)) ∧
      (Dilation.back L x ∉ O → ∀ᵐ y ∂μ, w (x,y) = 0) := by
  filter_upwards [Measure.ae_ae_of_ae_prod h] with x j
  exact ⟨fun i => samples_of_ae u hd (j.mono fun _ b => b.1 i),
    fun i => samples_of_ae v (by positivity) (j.mono fun _ b => b.2.1 i),
    fun i => j.mono fun _ b => b.2.2 i⟩

theorem Agrees.ball_inner (h : Agrees u v A O d L w) {x : Space} {r : ℝ}
    (sub : ball x r ⊆ Dilation.back L ⁻¹' A) :
    ∀ᵐ z ∂ν, z.1 ∈ ball x r → w z = distribution u d z.2 :=
  h.mono fun _ b i => b.1 (sub i)

theorem Agrees.ball_outer (h : Agrees u v A O d L w) {x : Space} {r : ℝ}
    (sub : ball x r ⊆ Dilation.back L ⁻¹' (O \ A)) :
    ∀ᵐ z ∂ν, z.1 ∈ ball x r → w z = distribution v (d*0.9) z.2 :=
  h.mono fun _ b i => b.2.1 (sub i)
