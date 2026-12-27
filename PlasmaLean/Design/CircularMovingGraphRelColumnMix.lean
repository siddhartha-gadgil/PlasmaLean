/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelRetardedMix
public import PlasmaLean.Design.CircularMovingGraphRelColumnReference

/-! # Transferring four spatial averages to a single kinetic test -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild
open Fields MeasureTheory Set Filter Topology

open Metric Real
open scoped NNReal


open scoped Interval


open MaxwellGroup Flight Flight.Species
open scoped ENNReal

namespace Column

open Metric
open scoped RealInnerProductSpace ContDiff

open Pulse.Retarded (mix_apply smooth_mix compact_mix)

variable {k : MaxwellGroup.Kernel} {U J : Space → MaxwellGroup.Fiber} {χ : Space → ℝ}

def Averaged (k : MaxwellGroup.Kernel) (U J : Space → MaxwellGroup.Fiber) :=
  ∀ᵐ x, U x = ∫ y, k.f (x-y) • J y

theorem Averaged.integrable (a : Averaged k U J) (i : Integrable J) : Integrable U := by
  have r := i.integrable_convolution
    (ContinuousLinearMap.lsmul ℝ (E := MaxwellGroup.Fiber) ℝ).flip
    (k.smooth.continuous.integrable_of_hasCompactSupport k.compact)
  exact r.congr (EventuallyEq.symm a)

theorem Averaged.transfer (a : Averaged k U J) (i : Integrable J)
    (c : Continuous χ) (d : HasCompactSupport χ) (z : Space) :
    (∫ x, χ (x-z) • U x) = ∫ y, Pulse.Retarded.mix k χ (y-z) • J y := by
  obtain ⟨C,b⟩ := d.exists_bound_of_continuous c
  have l : Integrable (fun p : Space × Space => k.f (p.1-p.2) • J p.2)
      (volume.prod volume) :=
    i.convolution_integrand (ContinuousLinearMap.lsmul ℝ (E := MaxwellGroup.Fiber) ℝ).flip
      (k.smooth.continuous.integrable_of_hasCompactSupport k.compact)
  have r := l.bdd_smul (φ:=fun p => χ (p.1-z)) C
    (c.comp (continuous_fst.sub continuous_const)).aestronglyMeasurable (ae_of_all _ fun _ => b _)
  refine Eq.trans ?_ ((integral_integral_swap (f := fun x y =>
    χ (x-z) • k.f (x-y) • J y) r).trans ?_)
  · apply integral_congr_ae
    filter_upwards [a] with x e
    rw [e,integral_smul]
  apply integral_congr_ae
  filter_upwards with y
  rw [mix_apply,← integral_smul_const]
  apply integral_congr_ae
  filter_upwards with x
  rw [smul_smul,mul_comm]

def four (k : MaxwellGroup.Kernel) := Pulse.Retarded.mix k (Pulse.Retarded.mix k (Pulse.Retarded.mix k k.f))

theorem four_average (k : MaxwellGroup.Kernel) (J : Current) (z : Space) :
    k.observe (k.blend (k.blend (k.source J))) z = ∫ y, four k (y-z) • J y := by
  have r : Averaged k (k.source J) J := k.source_ae J
  have l (V : MaxwellGroup.State) : Averaged k (k.blend V) V := k.blend_observe V
  have c : ContDiff ℝ 1 k.f := k.smooth.of_le (by simp)
  have a := smooth_mix k c k.compact
  have d := compact_mix k k.compact
  have i := L1.integrable_coeFn J
  have j := r.integrable i
  have y := (l _).integrable j
  refine Eq.trans ?_ (((l _).transfer y c.continuous k.compact z).trans
    (((l _).transfer j a.continuous d z).trans
      (r.transfer i (smooth_mix k a d).continuous (compact_mix k d) z)))
  apply integral_congr_ae
  filter_upwards with x
  rw [← k.even (x-z),neg_sub]

end Column

end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild
