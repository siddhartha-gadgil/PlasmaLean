/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelColumnEnergyBudget

/-! # Measurability of the dissipation and the angular errors -/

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

namespace Energy

open Change.Harmonic

variable {T e M P D Z L : ℝ} {d : Calibrated} {par : Parameters}
    {angle : Fin 6 → ℝ → ℝ} {H : ℝ → Space} {l r₀ : Seed (charges e)}
    (r : Realization T e M P D Z L d par angle H l r₀)

variable {h R A K B a b α : ℝ} {χ : Y → ℝ} {u : ℝ → ℝ}
    {Q : Fin 6 → ℝ × ℝ → Space → ℝ}

theorem dissipation_confined (d : Budget h R A K B χ u) (i : Fin 6) (α : ℝ)
    (pa : 0 < a) (pb : 0 < b) (m : 2*b ≤ h) :
    Confined T (fun t =>
      dissipation α (Change.Harmonic.weight χ u) (averaged r i a b t)) := by
  let W := Change.Harmonic.weight χ u
  have c : Continuous W := (Change.Harmonic.weight_smooth d.band d.profile.smooth).continuous
  have k : Continuous (fun x => W x * (α/‖x.2‖^3)) := by
    have j : (fun x => W x * (α/‖x.2‖^3)) = fun x => W x * softRate α b x.2 := by
      funext x
      by_cases l : W x = 0
      · simp [l]
      rw [(d.rate α pb m x l).2.2.2]
    rw [j]
    exact c.mul ((softRate_smooth _ _).continuous.comp continuous_snd)
  have q (j : Fin 3) : Confined T (fun t => rotation j (averaged r i a b t)) :=
    (confined_phase r i).first (rectangle_smooth _ _) (rectangle_compact pa pb)
      (species_local r i) (Confined.spatial (tangent_smooth j).continuous)
  exact (Confined.spatial k).mul (Confined.sum _ fun j => (q j).pow 2)

def rateIntegral (i : Fin 6) (α a b : ℝ) (W : Y → ℝ) (t : ℝ) :=
  ∫ x, dissipation α W (averaged r i a b t) x

theorem dissipation_int (d : Budget h R A K B χ u) (i : Fin 6) (α : ℝ)
    (pa : 0 < a) (pb : 0 < b) (m : 2*b ≤ h) :
    IntegrableOn (rateIntegral r i α a b (Change.Harmonic.weight χ u)) (Ioc 0 T) ∧
    ∀ t ∈ Icc 0 T, Integrable
      (dissipation α (Change.Harmonic.weight χ u) (averaged r i a b t)) := by
  have j := dissipation_confined r d i α pa pb m
  have l (t : ℝ) (x : Y) (hx : x ∉ tsupport χ) :
      dissipation α (Change.Harmonic.weight χ u) (averaged r i a b t) x = 0 := by
    simp [dissipation,Change.Harmonic.weight,image_eq_zero_of_notMem_tsupport hx]
  have k := d.band.compact.isCompact
  exact ⟨(j.joint k (fun t _ => l t)).integral_prod_left,
    fun t ht => j.slice_int k ht (l t)⟩

def errorTerm (i : Fin 6) (B R α a b t : ℝ) :=
  let k := rectangle a b
  let F := speciesPhase r i t
  penalty r.C B R α (driftError F k (speciesFlow r i t)) (spinError F k (softRate α b))

theorem error_confined (i : Fin 6) (B R α : ℝ) (pa : 0 < a) (pb : 0 < b) :
    Confined T (errorTerm r i B R α a b) := by
  have k := rectangle_compact pa pb
  have c := rectangle_smooth a b
  have f := confined_phase r i
  have e := f.drift c k (confined_flow r i)
  have l := f.spin c k (species_local r i) (softRate_bound α pb)
    (softRate_smooth _ _).continuous
  exact ((Confined.spatial continuous_const).mul (e.through continuous_abs)).add
    ((Confined.spatial continuous_const).mul
      (Confined.sum Finset.univ fun j => ((l j).through continuous_abs).pow 2))

end Energy

end Change

end Column

end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild
