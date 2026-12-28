/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelMeridianSharpHeatDuhamel

/-! # A uniform velocity envelope at the instant of release -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
open Bath.Burn Bath.Burn.Rel Rel.Mild CoilControl
open Rel.Kernel.Local.Reaction (Parameters)
open Rel.Transfer (Sensors)
open Fields MeasureTheory Set Filter Topology Metric Flight Flight.Species
open Pulse Cuts Real
open scoped RealInnerProductSpace Interval ContDiff NNReal
namespace Conduction.Transit.Heat

open Pulse Rel.Average Rel.Kernel Column.Change

variable {t u s h b R r z x y L a A K : ℝ}


open Bath Rel.Transfer Rel.Kernel.Local.Reaction Sample Transport MaxwellGroup
variable {τ β c ε P₀ R₀ N Q D C Λ tol ρ γ η width U M T J : ℝ}
    {w : Device τ β} {X : Zone w.a c 1} {Y : Zone w.a c 0.9}
    {par : Parameters} {sens : Sensors} {angle : Fin 6 → ℝ → ℝ}
    {W : Set Space}
    {run : MeteredRun w.v w.H X Y ε par P₀ R₀ N Q L sens angle W C Λ tol}
    {α : Fin 6 → ℝ} {i : Fin 6}
    {p g : Space}

variable {D₀ : ℝ} {d₀ : Preparation} {Z : Zone d₀ c D₀}

theorem weight_pos (i : Fin 6) : 0 ≤ carrierWeight i := abs_nonneg _

theorem weight_le (i : Fin 6) : carrierWeight i ≤ 2 := by
  fin_cases i <;> norm_num [carrierWeight,charges]

theorem dist_pos (Z : Zone d₀ c D₀) (k : ℝ) (pk : 0 ≤ k) (i : Fin 6) (p : Space) :
    0 ≤ distribution Z k (i,p) := mul_nonneg pk ((packets Z i).p p)

theorem dist_int (Z : Zone d₀ c D₀) (k : ℝ) (i : Fin 6) :
    Integrable (fun p => distribution Z k (i,p)) :=
  ((packets Z i).c.integrable_of_hasCompactSupport (packets Z i).k).const_mul k

theorem dist_mass (Z : Zone d₀ c D₀) (k : ℝ) (pk : 0 ≤ k) (i : Fin 6) :
    (∫ p, distribution Z k (i,p)) ≤ k := by
  have e := dist_eval Z k i (fun _ => 1) measurable_const
  simp only [mul_one,integral_const,smul_eq_mul] at e
  have j : (initialLaw Z i).real univ ≤ 1 := by
    have m := congrFun (initial_counts Z) i
    fin_cases i <;> norm_num at m ⊢ <;> linarith
  exact e.trans_le (mul_le_of_le_one_right pk j)

def initial (X : Zone d₀ c 1) (Y : Zone d₀ c 0.9) (i : Fin 6) (p : Space) :=
  2 * (distribution X 1 (i,p) + distribution Y (1*0.9) (i,p))

theorem initial_nonneg (X : Zone d₀ c 1) (Y : Zone d₀ c 0.9) (i : Fin 6) (p : Space) :
    0 ≤ initial X Y i p :=
  mul_nonneg (by norm_num) (add_nonneg (dist_pos X _ zero_le_one _ _)
    (dist_pos Y _ (by norm_num) _ _))

theorem initial_int (X : Zone d₀ c 1) (Y : Zone d₀ c 0.9) (i : Fin 6) :
    Integrable (initial X Y i) :=
  ((dist_int X _ i).add (dist_int Y _ i)).const_mul 2

theorem initial_mass (X : Zone d₀ c 1) (Y : Zone d₀ c 0.9) (i : Fin 6) (D : ℝ) :
    (∫ p, initial X Y i p ∂PhaseMoment.cap D) ≤ 4 := by
  refine (setIntegral_le_integral (initial_int X Y i) (ae_of_all _ (initial_nonneg X Y i))).trans ?_
  unfold initial
  rw [integral_const_mul,integral_add (dist_int X _ i) (dist_int Y _ i)]
  linarith [dist_mass X 1 zero_le_one i,dist_mass Y (1*0.9) (by norm_num) i]

theorem launch_majorant (run : MeteredRun w.v w.H X Y ε par P₀ R₀ N Q L sens angle W C Λ tol)
    (ht : tol ≤ 1) (i : Fin 6) :
    ∀ᵐ x, ∀ᵐ p, ‖run.cells 0 x (i,p)‖ ≤ initial X Y i p := by
  let r := run.run.run 0
  have a := r.nominal.2.1
  filter_upwards [Every.launch_eq run.traces,RelFiber.curry_ae ENNReal.one_ne_top r.w,
    Measure.ae_ae_of_ae_prod a,Measure.ae_ae_of_ae_prod r.relative] with x m e q h
  filter_upwards [species_ae e i,species_ae q i,species_ae h i] with p hw hp hu
  rw [m,atPoint,hw,Real.norm_eq_abs]
  have l : |r.w (x,i,p)| ≤ 2 * |r.base (x,i,p)| := by
    have g : |r.w (x,i,p) - r.base (x,i,p)| ≤ |r.base (x,i,p)| :=
      hu.1.trans (mul_le_of_le_one_left (abs_nonneg _) ht)
    linarith [abs_sub_abs_le_abs_sub (r.w (x,i,p)) (r.base (x,i,p))]
  apply l.trans
  apply mul_le_mul_of_nonneg_left _ (by norm_num : (0:ℝ) ≤ 2)
  have u := dist_pos X 1 zero_le_one i p
  have v := dist_pos Y (1*0.9) (by norm_num) i p
  by_cases n : Dilation.back Λ x ∈ PhaseData.core w.v.R w.v.z
  · rw [hp.1 n,abs_of_nonneg u]
    exact le_add_of_nonneg_right v
  by_cases b : Dilation.back Λ x ∈ PhaseData.core w.v.S w.v.w
  · rw [hp.2.1 ⟨b,n⟩,abs_of_nonneg v]
    exact le_add_of_nonneg_left u
  rw [hp.2.2 b,abs_zero]
  exact add_nonneg u v

end Conduction.Transit.Heat
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
