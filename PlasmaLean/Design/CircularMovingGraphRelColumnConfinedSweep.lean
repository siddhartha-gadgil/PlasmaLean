/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelColumnConfinedIntegral

/-! # Parameter integrals along a compact convolution kernel -/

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

local instance : (volume : Measure Y).IsAddHaarMeasure := by
  change ((volume : Measure ℝ).prod (volume : Measure Space)).IsAddHaarMeasure
  infer_instance

namespace Confined

variable {T : ℝ} {F G : ℝ → Y → ℝ} {V : ℝ → Y → Y} {k : Y → ℝ}

theorem via_kernel {S : Set Y} (s : IsCompact S)
    {g : ℝ → Y × Y → ℝ} (u : Confined T g)
    (off : ∀ t x y, x-y ∉ S → g t (x,y) = 0) :
    Confined T (fun t x => ∫ y, g t (x,y)) := by
  have a := u.pull
    (show Continuous (fun z : Y × Y => (z.1,z.1-z.2)) by fun_prop)
  have h := a.marginal s (by
    intro t _ x y l
    exact off t x _ (by simpa using l))
  have e (t : ℝ) (x : Y) : (∫ y, g t (x,x-y)) = ∫ y, g t (x,y) :=
    integral_sub_left_eq_self (fun y => g t (x,y)) volume x
  simp only [e] at h
  exact h

theorem smooth (u : Confined T F) (c : Continuous k) (s : HasCompactSupport k) :
    Confined T (fun t => sweep (F t) k) :=
  via_kernel s.isCompact ((u.pull continuous_snd).mul
    (spatial (c.comp (continuous_fst.sub continuous_snd))))
    (fun _ _ _ h => by simp [Function.comp_apply,image_eq_zero_of_notMem_tsupport h])

theorem gradient (u : Confined T F) (c : ContDiff ℝ ∞ k) (s : HasCompactSupport k)
    (v : Confined T V) :
    Confined T (fun t => convection (F t) k (V t)) := by
  have a : Confined T (fun _ (z : Y × Y) => fderiv ℝ k (z.1-z.2)) :=
    spatial ((c.continuous_fderiv (by simp)).comp (continuous_fst.sub continuous_snd))
  have m := (a.pair (v.pull continuous_snd)).through
    (show Continuous (fun z : (Y →L[ℝ] ℝ) × Y => z.1 z.2) by fun_prop)
  exact via_kernel (s.fderiv ℝ).isCompact ((u.pull continuous_snd).mul m)
    (fun _ _ _ h => by simp [image_eq_zero_of_notMem_tsupport h])

theorem first (u : Confined T F) (c : ContDiff ℝ ∞ k) (s : HasCompactSupport k)
    (l : ∀ t, LocallyIntegrable (F t) volume) (v : Confined T V) :
    Confined T (fun t x => fderiv ℝ (sweep (F t) k) x (V t x)) := by
  have a : Confined T (fun _ (z : Y × Y) => fderiv ℝ k (z.1-z.2)) :=
    spatial ((c.continuous_fderiv (by simp)).comp (continuous_fst.sub continuous_snd))
  have m := (a.pair (v.pull continuous_fst)).through
    (show Continuous (fun z : (Y →L[ℝ] ℝ) × Y => z.1 z.2) by fun_prop)
  simp_rw [fun t => sweep_deriv (l t) c s,sweep]
  exact via_kernel (s.fderiv ℝ).isCompact ((u.pull continuous_snd).mul m)
    (fun _ _ _ h => by simp [image_eq_zero_of_notMem_tsupport h])

theorem second (u : Confined T F) (c : ContDiff ℝ ∞ k) (s : HasCompactSupport k)
    (l : ∀ t, LocallyIntegrable (F t) volume) {v : Y → Y} (d : Continuous v) :
    Confined T (fun t x => fderiv ℝ (fderiv ℝ (sweep (F t) k)) x (v x) (v x)) := by
  have a : Continuous (fun z : Y × Y =>
      fderiv ℝ (fderiv ℝ k) (z.1-z.2) (v z.1) (v z.1)) :=
    ((((c.fderiv_right (m:=1) (by simp)).continuous_fderiv one_ne_zero).comp
      (continuous_fst.sub continuous_snd)).clm_apply (d.comp continuous_fst)).clm_apply
        (d.comp continuous_fst)
  simp_rw [fun t => sweep_second (l t) c s,sweep]
  exact via_kernel ((s.fderiv ℝ).fderiv ℝ).isCompact
    ((u.pull continuous_snd).mul (spatial a))
    (fun _ _ _ h => by simp [image_eq_zero_of_notMem_tsupport h])


end Confined

end Change

end Column

end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild
