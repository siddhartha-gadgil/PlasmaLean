/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelLaunchSeed
public import PlasmaLean.Design.CircularMovingGraphRelKineticWall

/-! # Two-cell launch for the six-species kinetic evolution -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Flight.Species
open Fields Set MeasureTheory Filter Topology Metric Mild
open scoped ENNReal

open Kernel Real
open PlasmaLean.Circular.Construction.Flow.Persist.Burn

structure Packet (ρ : Measure Space) where
  f : Space → ℝ
  c : Continuous f
  k : HasCompactSupport f
  p : ∀ x, 0 ≤ f x
  eval : ∀ g : Space → ℝ, Measurable g → (∫ x, f x * g x) = ∫ x, g x ∂ρ


namespace Packet
variable {ρ : Measure Space}

def expand (d : Packet ρ) (r : ℝ) (pr : 0 < r) :
    Packet (ρ.map (fun x => r • x)) where
  f x := d.f (r⁻¹ • x) / r ^ Module.finrank ℝ Space
  c := by have := d.c; fun_prop
  k := by
    refine HasCompactSupport.intro (d.k.image (show Continuous (fun x : Space => r • x) by fun_prop)) ?_
    intro x h
    rw [show d.f (r⁻¹ • x) = 0 from Classical.byContradiction fun ne =>
      h ⟨_,subset_tsupport _ ne,smul_inv_smul₀ pr.ne' x⟩,zero_div]
  p x := div_nonneg (d.p _) (by positivity)
  eval g mg := by
    rw [integral_map (by fun_prop) mg.aestronglyMeasurable,
      ← d.eval (fun x => g (r • x)) (by fun_prop)]
    have h := Measure.integral_comp_inv_smul_of_nonneg (volume : Measure Space)
      (fun x => d.f x * g (r • x)) pr.le
    simp only [smul_inv_smul₀ pr.ne',smul_eq_mul] at h
    simp_rw [div_mul_eq_mul_div,integral_div,h]
    field_simp

def electron {m cap : ℝ} (p : Profile m cap) : Packet p.law where
  f := p.density
  c := p.window.smooth.continuous
  k := p.window.compact
  p := p.window.nonneg
  eval g _ := by
    rw [Profile.law,integral_withDensity_eq_integral_toReal_smul
      p.window.smooth.continuous.measurable.ennreal_ofReal (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
    simp_rw [ENNReal.toReal_ofReal (p.window.nonneg _),smul_eq_mul]

def fuel {θ : ℝ} (ht : θ ∈ Icc 15 15.01) : Packet (survivors ht (fun _ => 1)) := by
  let a := window_filter.cut ht
  have mass : 0 < a.mass := lt_of_lt_of_le (by norm_num : (0:ℝ) < 0.99999) a.mass_bound.1
  refine ⟨fun x => gasMax 1 x * (a.c x * (1/2)) / a.mass,?_,?_,?_,?_⟩
  · have h : Continuous a.c := window_smooth.continuous.comp
      (show Continuous (energyAt θ) by unfold energyAt; fun_prop)
    unfold gasMax
    fun_prop
  · refine HasCompactSupport.intro (isCompact_closedBall 0 4) ?_
    intro x h
    rw [mem_closedBall_zero_iff,not_le] at h
    have u : 200 ≤ energyAt θ x := by
      unfold energyAt
      nlinarith [ht.1,mul_le_mul_of_nonneg_right ht.1 (sq_nonneg ‖x‖)]
    rw [show a.c x = 0 from window_off _ u]
    ring
  · intro x
    exact div_nonneg (mul_nonneg (gasMax_pos zero_lt_one _).le
      (mul_nonneg (a.range x).1 (by norm_num))) mass.le
  · intro g _
    rw [survivors,integral_withDensity_eq_integral_toReal_smul
      (by fun_prop) (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
    unfold Kernel.law
    rw [Cutoff.integral_law,integral_standard,← integral_div]
    apply integral_congr_ae
    filter_upwards with x
    rw [ENNReal.toReal_ofReal (by norm_num : (0:ℝ) ≤ 1/2),smul_eq_mul]
    unfold a
    ring

def ion {θ m : ℝ} (ht : θ ∈ Icc 15 15.01) (pm : 0 < m) (hm : 0 < restEnergy m)
    {f : ℝ → Space → ℝ} (h : ∀ x, f 0 x = 1) : Packet (survivorLaw ht m f 0) := by
  have pt := (by norm_num : (0:ℝ) < 15).trans_le ht.1
  have e : fuelMomentum m θ =
      fun x => (restEnergy m * ((299792458:ℝ)⁻¹ * (√(m/θ))⁻¹)) • x := by
    funext x
    simp only [fuelMomentum,scaled,smul_smul]
  rw [survivorLaw,e,show f 0 = fun _ => 1 from funext h]
  exact (fuel ht).expand _ (by positivity)

theorem mass (d : Packet ρ) : (∫ x, d.f x) = ρ.real univ := by
  simpa using d.eval (fun _ => 1) measurable_const

def empty : Packet 0 := ⟨fun _ => 0,continuous_const,HasCompactSupport.zero,
  fun _ => le_rfl,fun _ _ => by simp⟩
