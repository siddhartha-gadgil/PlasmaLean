/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphRelStationaryPrefix

/-! # Deuterium and tritium loss against every momentum test -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel

open MeasureTheory Set PlasmaLean.Contract
open scoped NNReal

open Fields Real
open scoped RealInnerProductSpace

namespace Kernel

open Filter Topology Metric
open scoped ContDiff

open PlasmaLean.Circular.Construction.Flow.Persist.Burn

variable {θ m q : ℝ} {u v : ℝ → Space → ℝ} {k : Space × Space → ℝ}

/-- Physical momentum support on the standard draw space, before depletion. -/
theorem draw_bound (ht : θ ∈ Icc (15:ℝ) 15.01) (pm : 0 < m)
    (hm : 1875000 < restEnergy m) (cap : restEnergy m + 200 < momentumCap) :
    ∀ᵐ z ∂law ht, ‖fuelMomentum m θ z‖ < momentumCap := by
  have r : 0 < restEnergy m := by linarith only [hm]
  have pt : 0 < θ := by linarith only [ht.1]
  filter_upwards [fuel_support ht] with z hz
  refine lt_of_le_of_lt ((shell_bounds r _).1.trans (add_le_add_right ?_ _)) cap
  rw [momentum_energy r, ← fuelK_eq pm hm pt hz]
  exact (le_abs_self _).trans (fuelK_bound hm θ z)

/-- The exact single-fuel source, including the initial one half abundance. -/
theorem fuel_test_equation (ht : θ ∈ Icc (15:ℝ) 15.01)
    (d : Depletion (law ht) (law ht) q 10 k u v) (pm : 0 < m)
    (hm : 1875000 < restEnergy m) (cap : restEnergy m + 200 < momentumCap)
    {f : Space → ℝ} (cf : Continuous f) :
    PrefixEquation (fun t => ∫ p, f p ∂survivorLaw ht m u t)
      (fun t => -spent (law ht) (law ht) q k u v
        (fun z => f (fuelMomentum m θ z.1)) t) := by
  obtain ⟨F,C,mF,bF,eF⟩ := bounded_extension cf
  let G := F ∘ fuelMomentum m θ
  have mg : Measurable G := mF.comp (fuelMomentum_measurable _ _)
  have bg (z) : ‖G z‖ ≤ C := bF _
  have eq : ∀ᵐ z ∂law ht, G z = f (fuelMomentum m θ z) :=
    (draw_bound ht pm hm cap).mono fun _ h => eF _ h
  have p : PrefixEquation (fun t => (∫ z, G z * u t z ∂law ht) / 2)
      (fun t => -spent (law ht) (law ht) q k u v (fun z => G z.1) t) := by
    refine PrefixEquation.of_deriv ((d.survivor_continuous mg bg).div_const _)
      (d.continuous_spent (mg.comp measurable_fst) (B := C) (fun z => bg z.1)).neg ?_
    intro t h
    convert (d.derivative h mg bg).div_const 2 using 1
    unfold spent
    ring
  refine p.congr ?_ ?_
  · intro t h
    dsimp only
    rw [survivor_test ht m (d.du t h).1 (d.fraction h) cf.measurable]
    congr 1
    exact integral_congr_ae (eq.mono fun _ he => by simp only [he])
  · intro t _
    dsimp only [spent]
    congr 2
    apply integral_congr_ae
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae eq] with z hz
    rw [hz]

namespace Zone

variable {a : Preparation} {c N : ℝ} (z : Zone a c N)

/-- A single event functional on the two launch draws using the shared
relativistic incident kernel and both time-dependent survival factors. -/
def eventTest (G : Space × Space → ℝ) :=
  spent (law a.ht) (law a.ht) (0.01 * N) (kernel c a.θ) z.u z.v G

/-- One deuteron is lost per event at its actual incoming momentum. -/
def deuteronSource (f : Space → ℝ) (t : ℝ) :=
  -z.eventTest (fun y => f (fuelMomentum Bosch.D a.θ y.1)) t

/-- One triton is lost at the other incoming momentum of the same event. -/
def tritonSource (f : Space → ℝ) (t : ℝ) :=
  -z.eventTest (fun y => f (fuelMomentum Bosch.Tm a.θ y.2)) t

/-- The first fuel equation on the complete pulse. -/
theorem deuteron_equation : SpeciesEquation z.deuterons Collision.D z.deuteronSource := by
  refine ⟨fun _ h => (z.fuel_rotation h).1,fun _ cf =>
    fuel_test_equation a.ht z.d (by norm_num [Bosch.D]) Collision.masses.1 ?_ cf⟩
  change Collision.D + 200 < momentumCap
  have h := Collision.masses.2.2.1.2
  unfold Collision.M at h
  unfold momentumCap
  linarith only [h, Collision.positive.2.1]

/-- The triton loss is written in the same ordered pair measure as the
deuteron loss by a measure-preserving swap. -/
theorem triton_equation : SpeciesEquation z.tritons Collision.T z.tritonSource := by
  refine ⟨fun _ h => (z.fuel_rotation h).2,?_⟩
  intro f cf
  have cap : Collision.T + 200 < momentumCap := by
    have h := Collision.masses.2.2.1.2
    unfold Collision.M at h
    unfold momentumCap
    linarith only [h, Collision.positive.1]
  refine (fuel_test_equation a.ht z.d.flip (by norm_num [Bosch.Tm]) Collision.masses.2.1
    cap cf).congr (fun _ _ => rfl) ?_
  intro t _
  dsimp only [tritonSource,eventTest,spent]
  congr 2
  rw [← integral_prod_swap]
  refine integral_congr_ae (ae_of_all _ fun p => ?_)
  simp only [Prod.fst_swap,Prod.snd_swap]
  ring

end Zone

end Kernel

end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel
