/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelPerturbNonzero
public import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm

/-! # Independent essentially bounded launch amplitudes for D, T and electrons -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric.Perturb
open Fields Set Filter Topology Metric MeasureTheory
open Bath.Burn.Rel Flight Flight.Species Mild

open PlanarCap Kernel.Local.Reaction
open scoped ENNReal

/-- Three independent closed spatial L∞ balls modulo almost-everywhere equality. -/
abbrev Amplitudes (V : Set Space) (δ : ℝ) :=
  Fin 3 → ↥(closedBall (0 : Lp ℝ ∞ (volume.restrict V)) δ)

namespace Amplitudes

variable {U V I O : Set Space} {δ Λ : ℝ} {α : Kernel.Preparation} {κ : ℝ}
    {X : Kernel.Zone α κ 1} {Y : Kernel.Zone α κ 0.9} {w : Total}

def slot (i : Fin 3) : Fin 6 := ⟨i.val,lt_trans i.isLt (by norm_num)⟩

open Classical in
def value (f : Amplitudes V δ) (j : Fin 6) (x : Space) : ℝ :=
  if h : j.val < 3 then
    if x ∈ V ∧ |(f ⟨j.val,h⟩).val x| ≤ δ then (f ⟨j.val,h⟩).val x else 0
  else 0

theorem bound (f : Amplitudes V δ) (j : Fin 6) (x : Space) :
    |value f j x| ≤ δ := by
  have p := (norm_nonneg _).trans (mem_closedBall_zero_iff.mp (f 0).property)
  unfold value
  split
  · split
    · exact ‹_ ∧ _›.2
    simpa
  simpa

theorem measurable (m : MeasurableSet V) (f : Amplitudes V δ) :
    Measurable (Function.uncurry (value f)) := by
  apply measurable_from_prod_countable_right
  intro j
  by_cases h : j.val < 3
  · have t := (Lp.stronglyMeasurable (f ⟨j.val,h⟩).val).measurable
    simp only [Function.uncurry_apply_pair,value,h,dite_eq_left]
    exact Measurable.ite (m.inter (measurableSet_le t.norm measurable_const)) t measurable_const
  simp only [Function.uncurry_apply_pair,value,h,dite_eq_right,not_false_eq_true]
  exact measurable_const

theorem value_ae (m : MeasurableSet V) (f : Amplitudes V δ) (i : Fin 3) :
    value f (slot i) =ᵐ[volume.restrict V] ⇑(f i).val := by
  have a : ∀ᵐ x ∂volume.restrict V, ‖(f i).val x‖ ≤ ‖(f i).val‖ := by
    simpa only [Lp.norm_def,toReal_eLpNorm] using
      ae_le_lpNorm_exponent_top (Lp.memLp (f i).val)
  filter_upwards [ae_restrict_mem m,a] with x hx b
  have c : |(f i).val x| ≤ δ := b.trans (mem_closedBall_zero_iff.mp (f i).property)
  simp [value,slot,i.isLt,hx,c]

/-- Extend by zero outside the selected patch. The harmonic multiplier is
zero on the three product species, which are absent initially. -/
def profile (m : MeasurableSet V) (k : V ⊆ U) (f : Amplitudes V δ) : Profile U δ :=
  Profile.harmonic (fun z => value f z.2.1 z.1)
    ((measurable m f).comp (show Measurable (fun z : Space × Fin 6 × ℝ =>
      (z.2.1,z.1)) by fun_prop))
    (fun _ => bound _ _ _) (fun z h => by
      have n : z.1 ∉ V := mt (@k _) h
      simp [value,n])

theorem packet_nonzero {N : ℝ} (Z : Kernel.Zone α κ N) (n : 0 < N) (i : Fin 3) :
    ¬ ∀ᵐ p, distribution Z N (slot i,p) = 0 := by
  intro h
  have t := dist_eval Z N (slot i) (fun _ => 1) measurable_const
  rw [integral_eq_zero_of_ae (h.mono fun p hp => by simp [hp]),integral_const,
    smul_eq_mul,congrFun (initial_counts Z) (slot i)] at t
  fin_cases i <;> norm_num [slot,n.ne',n.ne] at t

/-- On any measurable patch of the occupied outer domain, different
amplitude triples give different actual launch states in phase L¹. -/
theorem injective (m : MeasurableSet V) (k : V ⊆ U) (o : V ⊆ Dilation.back Λ ⁻¹' O)
    (d : δ ≤ 1) (h : Agrees X Y I O 1 Λ w) :
    Function.Injective (fun f : Amplitudes V δ => (profile m k f).modulate d w) := by
  intro f g eq
  have e := (profile m k f).rep d h
  change (profile m k f).modulate d w = (profile m k g).modulate d w at eq
  rw [eq] at e
  have z := Measure.ae_ae_of_ae_prod (e.symm.trans ((profile m k g).rep d h))
  funext i
  apply Subtype.ext
  apply Lp.ext
  filter_upwards [ae_restrict_mem m,ae_restrict_of_ae z,value_ae m f i,value_ae m g i]
    with x hx a b c
  rw [← b,← c]
  by_contra diff
  have vanish : ∀ᵐ p, datum X Y I O Λ (x,slot i,p) = 0 := by
    filter_upwards [species_ae a (slot i),cubic_ae] with p hp nz
    by_contra ne
    exact diff (mul_right_cancel₀ nz (add_left_cancel (mul_right_cancel₀ ne hp)))
  have r := o hx
  by_cases j : x ∈ Dilation.back Λ ⁻¹' I
  · apply packet_nonzero X zero_lt_one i
    simpa only [datum,particles,j,ite_true] using vanish
  apply packet_nonzero Y (by norm_num) i
  simpa only [datum,particles,j,r,ite_false,ite_true,one_mul] using vanish

end Amplitudes

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric.Perturb
