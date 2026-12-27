/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelColumnInterfaces

/-! # Time primitives identified by terminal-zero tests -/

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
open Rel.Kernel Rel.Kernel.Local

open Kernel.Local.Reaction Planar

namespace Change

variable {T : ℝ} {r f g : ℝ → ℝ}

def backward (T : ℝ) (g : ℝ → ℝ) (s : ℝ) := ∫ t in s..T, g t

theorem backward_deriv (c : Continuous g) (T s : ℝ) :
    HasDerivAt (backward T g) (-g s) s :=
  intervalIntegral.integral_hasDerivAt_left (c.intervalIntegrable _ _)
    c.stronglyMeasurable.stronglyMeasurableAtFilter c.continuousAt

theorem backward_cont (c : Continuous g) (T : ℝ) : Continuous (backward T g) :=
  continuous_iff_continuousAt.mpr fun s => (backward_deriv c T s).continuousAt

def prefixIntegral (r : ℝ → ℝ) (t : ℝ) := ∫ s in Ioc 0 t, r s

theorem prefix_pair (i : IntegrableOn r (Ioc 0 T)) (j : IntegrableOn g (Ioc 0 T)) :
    (∫ t in Ioc 0 T, prefixIntegral r t * g t) =
    ∫ s in Ioc 0 T, r s * backward T g s := by
  let W (s t : ℝ) := if s < t then r s * g t else 0
  have w : Integrable (Function.uncurry W)
      ((volume.restrict (Ioc 0 T)).prod (volume.restrict (Ioc 0 T))) := by
    exact (Integrable.mul_prod i j).indicator (measurableSet_lt measurable_fst measurable_snd)
  refine Eq.trans ?_ ((integral_integral_swap (f := W) w).symm.trans ?_)
  · apply setIntegral_congr_fun measurableSet_Ioc
    intro t ht
    have u : Iio t ∩ Ioc (0:ℝ) T = Ioo 0 t := by
      ext s
      exact ⟨fun m => ⟨m.2.1,m.1⟩,fun m => ⟨m.2,m.1,m.2.le.trans ht.2⟩⟩
    change prefixIntegral r t * g t =
      ∫ s in Ioc 0 T, (Iio t).indicator (fun x => r x * g t) s
    rw [integral_indicator measurableSet_Iio,Measure.restrict_restrict measurableSet_Iio,
      u,Measure.restrict_congr_set Ioo_ae_eq_Ioc,integral_mul_const,prefixIntegral]
  apply setIntegral_congr_fun measurableSet_Ioc
  intro s hs
  have u : Ioi s ∩ Ioc (0:ℝ) T = Ioc s T := by
    ext t
    exact ⟨fun m => ⟨m.1,m.2.2⟩,fun m => ⟨m.1,hs.1.trans m.1,m.2⟩⟩
  change (∫ t in Ioc 0 T, (Ioi s).indicator (fun x => r s * g x) t) =
    r s * backward T g s
  rw [integral_indicator measurableSet_Ioi,Measure.restrict_restrict measurableSet_Ioi,
    u,integral_const_mul,backward,intervalIntegral.integral_of_le hs.2]

theorem prefix_cont (p : 0 ≤ T) (j : IntegrableOn r (Ioc 0 T)) :
    ContinuousOn (prefixIntegral r) (Icc 0 T) := by
  have i := (intervalIntegrable_iff_integrableOn_Ioc_of_le p).mpr j
  have v := intervalIntegral.continuousOn_primitive_interval' i left_mem_uIcc
  rw [uIcc_of_le p] at v
  exact v.congr fun _ hs => (intervalIntegral.integral_of_le hs.1).symm

def representative (x : ℝ) (r : ℝ → ℝ) (t : ℝ) := x + prefixIntegral r t

theorem rep_initial (x : ℝ) (r : ℝ → ℝ) : representative x r 0 = x := by
  simp [representative,prefixIntegral]

theorem rep_cont (x : ℝ) (p : 0 ≤ T) (j : IntegrableOn r (Ioc 0 T)) :
    ContinuousOn (representative x r) (Icc 0 T) :=
  continuousOn_const.add (prefix_cont p j)

theorem rep_ae {x : ℝ} (p : 0 ≤ T) (i : IntegrableOn f (Ioc 0 T))
    (j : IntegrableOn r (Ioc 0 T))
    (eq : ∀ g : ℝ → ℝ, Continuous g → (∫ t in Ioc 0 T, f t * g t) =
      x * backward T g 0 + ∫ s in Ioc 0 T, r s * backward T g s) :
    f =ᵐ[volume.restrict (Ioc 0 T)] representative x r := by
  have u := ((rep_cont x p j).integrableOn_compact (μ:=volume) isCompact_Icc).mono_set Ioc_subset_Icc_self
  apply ae_eq_of_integral_contDiff_smul_eq i.locallyIntegrable u.locallyIntegrable
  intro g c _
  have e := c.continuous
  have ig := (e.integrableOn_Icc (μ:=volume) (a:=0) (b:=T)).mono_set Ioc_subset_Icc_self
  have ip := (((prefix_cont p j).mul e.continuousOn).integrableOn_compact (μ:=volume)
    isCompact_Icc).mono_set Ioc_subset_Icc_self
  change IntegrableOn (fun t => prefixIntegral r t * g t) (Ioc 0 T) at ip
  simp only [smul_eq_mul,mul_comm (g _),representative,add_mul]
  rw [integral_add (Integrable.const_mul ig x) ip,eq g e,prefix_pair j ig,
    integral_const_mul,backward,intervalIntegral.integral_of_le p]

end Change

end Column

end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild
