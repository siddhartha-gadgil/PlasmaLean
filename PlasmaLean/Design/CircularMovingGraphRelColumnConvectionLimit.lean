/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelColumnConvectionSpin
public import PlasmaLean.Design.CircularMovingGraphRelColumnTranslateAngular

/-! # Strong local convergence of the actual angular error -/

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

variable {F k : Y → ℝ} {N : Space → ℝ} {a δ : ℝ}

theorem spin_integral (m : LocallyIntegrable F volume) (c : ContDiff ℝ ∞ k)
    (s : HasCompactSupport k) (h : Line.Bounded N) (j : Fin 3) (x : Y) :
    spinError F k N j x = ∫ u, (N (x.2-u.2) - N x.2) *
      fderiv ℝ k u (tangent j x) * F (x-u) := by
  let g (u : Y) := (N (x.2-u.2) - N x.2) * fderiv ℝ k u (tangent j x) * F (x-u)
  have l := weighted_local h m
  have u := sweep_first_int l c s x (tangent j x)
  have v := (sweep_first_int m c s x (tangent j x)).const_mul (N x.2)
  change spinError F k N j x = ∫ u, g u
  rw [← integral_sub_left_eq_self g volume x,spinError,rotation,rotation,
    sweep_deriv l c s,sweep_deriv m c s,sweep,sweep,← integral_const_mul,← integral_sub u v]
  apply integral_congr_ae
  filter_upwards with y
  simp only [g,weightedPhase,sub_sub_cancel,Prod.snd_sub]
  ring

theorem spin_actual (m : LocallyIntegrable F volume) (α : ℝ) (pa : 0 < a)
    (ha : a ≤ 1) (p : 0 < δ) (j : Fin 3) (x : Y) (l : 2*δ ≤ ‖x.2‖) (t : ℝ) :
    spinError F (rectangle (a*δ) δ) (softRate α δ) j x =
      ∫ u, Translate.angularCoeff a (fun p => α/‖p‖^3) j δ (t,x) u * F (x-u) := by
  rw [spin_integral m (rectangle_smooth _ _) (rectangle_compact (mul_pos pa p) p)
    (softRate_bound _ p)]
  apply integral_congr_ae
  filter_upwards with u
  by_cases h : δ < ‖u‖
  · simp [Translate.angularCoeff,Translate.rectangle_deriv_off pa ha p h]
  have q : δ ≤ ‖x.2-u.2‖ := by
    linarith [norm_sub_norm_le x.2 u.2,norm_snd_le u]
  rw [softRate_eq α p q,softRate_eq α p (by linarith : δ ≤ ‖x.2‖)]
  rfl

variable {T e M P D Z L : ℝ} {d : Calibrated} {par : Parameters}
    {angle : Fin 6 → ℝ → ℝ} {H : ℝ → Space} {l r₀ : Seed (charges e)}
    (r : Realization T e M P D Z L d par angle H l r₀)

theorem species_meas (i : Fin 6) :
    Measurable (Function.uncurry (speciesPhase r i)) :=
  slice_meas (density_meas r.solution.bounds.phase i L)

theorem species_bound (i : Fin 6) (t : ℝ) (x : Y) : ‖speciesPhase r i t x‖ ≤ r.C :=
  density_bound r.solution.bounds.phase i L _ _

theorem spin_limit {η R : ℝ} {A : Set Y} (k : IsCompact A)
    (p : 0 < η) (s : ∀ x ∈ A, ‖x.2‖ ∈ Icc (2*η) R)
    (i : Fin 6) (α : ℝ) (pa : 0 < a) (ha : a ≤ 1) (j : Fin 3) :
    Tendsto (fun δ => ∫ t in Ioc 0 T, ∫ x in A,
      |spinError (speciesPhase r i t) (rectangle (a*δ) δ) (softRate α δ) j x|^2)
      (𝓝[>] 0) (𝓝 0) := by
  let K := Icc (0:ℝ) T ×ˢ A
  have u : IsCompact K := isCompact_Icc.prod k
  have v : ∀ z ∈ K, ‖z.2.2‖ ∈ Icc (2*η) R := fun _ h => s _ h.2
  have m := species_meas r i
  have l : MemLp (Function.uncurry (speciesPhase r i)) 2
      (volume.restrict (cthickening η K)) := by
    simpa using Translate.bounded_collar (η:=η) (M:=r.C) m u
      (ae_of_all _ (fun z => by rw [← Real.norm_eq_abs]; exact species_bound r i z.1 z.2)) 2
  apply (Translate.angular_cube u.measurableSet m p l pa ha α v j).product.congr'
  filter_upwards [Ioo_mem_nhdsGT p] with δ b
  rw [integral_Icc_eq_integral_Ioc]
  apply integral_congr_ae
  filter_upwards with t
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem k.measurableSet] with x h
  rw [spin_actual (species_local r i t) α pa ha b.1 j x (by linarith [b.2,(s x h).1]) t]
  rfl

end Change

end Column

end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild
