/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelColumnWeakSpinLimit

/-! # One common smoothing path controls the actual angular equation for all species -/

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

namespace WeakSpin

open Translate

variable {η R a : ℝ} {K : Set Y}

variable {T e M P D Z L : ℝ} {d : Calibrated} {par : Parameters}
    {angle : Fin 6 → ℝ → ℝ} {H : ℝ → Space} {l r₀ : Seed (charges e)}
    (r : Realization T e M P D Z L d par angle H l r₀)

variable (rate : Fin 6 → ℝ) (p : ∀ i, 0 ≤ rate i)
    (law : ∀ i s, 0 < s → angle i s = rate i/s^3)
    (k : IsCompact K) (pe : 0 < η) (s : ∀ x ∈ K, ‖x.2‖ ∈ Icc (2*η) R)

include p law k pe s

theorem angular_limit (i : Fin 6) (j : Fin 3) (pa : 0 < a) (ha : a ≤ 1) :
    Tendsto (fun δ => ∫ t in Ioc 0 T, ∫ x in K,
      |remainder (speciesPhase r i) (rate i) (a*δ) δ j t x|^2) (𝓝[>] 0) (𝓝 0) := by
  rcases (p i).eq_or_lt with z | u
  · have zero (F : Y → ℝ) (δ : ℝ) :
        spinError F (rectangle (a*δ) δ) (softRate 0 δ) j = (0 : Y → ℝ) := by
      have h : sweep (weightedPhase (softRate 0 δ) F) (rectangle (a*δ) δ) =
          (0 : Y → ℝ) := by ext; simp [weightedPhase,softRate,sweep]
      ext
      simp [spinError,h,softRate,rotation]
    simp [← z,remainder,zero,rotation]
  have m : ∀ x ∈ cthickening η K, x.2 ≠ 0 := by
    intro x hx e
    obtain ⟨y,hy,q⟩ := mem_thickening_iff.mp
      (cthickening_subset_thickening' (by positivity : 0 < 2*η) (by linarith) K hx)
    rw [dist_eq_norm_sub] at q
    have h := norm_snd_le (x-y)
    rw [Prod.snd_sub,e,zero_sub,norm_neg] at h
    exact (not_lt_of_ge (s y hy).1) (h.trans_lt q)
  obtain ⟨G,g⟩ := realize r rate p law k.cthickening m i u j
  exact g.limit (confined_phase r i) (species_local r i) k pe s (rate i) pa ha

theorem path :
    ∃ b : ScalePath, (∀ n, b.δ n < η) ∧
      (∀ i, Tendsto (fun n => ∫ t in Ioc 0 T, ∫ x in K,
        |driftError (speciesPhase r i t) (b.k n) (speciesFlow r i t) x|) atTop (𝓝 0)) ∧
      (∀ i j, Tendsto (fun n => ∫ t in Ioc 0 T, ∫ x in K,
        |remainder (speciesPhase r i) (rate i) (b.a n*b.δ n) (b.δ n) j t x|^2)
        atTop (𝓝 0)) := by
  let f (i : Fin 6) (a δ : ℝ) := ∫ t in Ioc 0 T, ∫ x in K,
    |driftError (speciesPhase r i t) (rectangle (a*δ) δ) (speciesFlow r i t) x|
  let g (w : Fin 6 × Fin 3) (a δ : ℝ) := ∫ t in Ioc 0 T, ∫ x in K,
    |remainder (speciesPhase r w.1) (rate w.1) (a*δ) δ w.2 t x|^2
  have h (i : Fin 6) : ∃ C : ℝ, ∀ a ∈ Ioc (0:ℝ) 1, ∀ ε > (0:ℝ), ∀ᶠ δ in 𝓝[>] (0:ℝ),
      f i a δ ≤ ε + C*a := by
    have c : 0 ≤ r.C := (norm_nonneg _).trans (species_bound r i 0 0)
    obtain ⟨C,_,b⟩ := Translate.signal r i k (species_meas r i) c
      (ae_of_all _ fun z => by rw [← Real.norm_eq_abs]; exact species_bound r i z.1 z.2)
    exact ⟨C,fun a ha ε hε => (b a ha ε hε).mono fun _ j => j.2⟩
  have l (w : Fin 6 × Fin 3) (a : ℝ) (b : a ∈ Ioc (0:ℝ) 1) :
      Tendsto (g w a) (𝓝[>] 0) (𝓝 0) :=
    angular_limit r rate p law k pe s w.1 w.2 b.1 b.2
  have u (i : Fin 6) (a δ : ℝ) : 0 ≤ f i a δ :=
    integral_nonneg fun _ => integral_nonneg fun _ => abs_nonneg _
  have v (w : Fin 6 × Fin 3) (a δ : ℝ) : 0 ≤ g w a δ :=
    integral_nonneg fun _ => integral_nonneg fun _ => sq_nonneg _
  obtain ⟨b,d,y,z⟩ := ScalePath.select f g u v h l pe
  exact ⟨b,d,y,fun i j => z (i,j)⟩

end WeakSpin

end Change

end Column

end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild
