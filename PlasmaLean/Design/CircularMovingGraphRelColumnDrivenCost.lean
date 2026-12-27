/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelColumnMeasured
public import PlasmaLean.Design.CircularMovingGraphRelColumnDescentBroadSolution

/-! # The driven field cost against a radial background -/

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

open Kernel.Local.Reaction Planar
open Average (Spacetime)


variable {T e M P D Z L A : ℝ} {d : Calibrated} {par : Parameters}
    {angle : Fin 6 → ℝ → ℝ} {H : ℝ → Space} {l r₀ : Seed (charges e)}
    (r : Realization T e M P D Z L d par angle H l r₀)
    {V : ℝ → Cell} {χ : Pulse.Exterior.Profile} {ψ : ℝ × Space → ℝ}

theorem RadialPath.flow {ρ : ℝ} {G : ℝ → Cell → Cell} (v : RadialPath T ρ G V χ)
    (e : ℝ) {t : ℝ} (ht : t ∈ Icc 0 T) :
    Kinetic.flowAt e (V t) = 0 := by
  let m : Species.Momentum ≃ᵐ Species.Momentum :=
    (MeasurableEquiv.refl _).prodCongr (MeasurableEquiv.neg _)
  have pm : MeasurePreserving (⇑m) Species.μ Species.μ :=
    (MeasurePreserving.id _).prod (Measure.measurePreserving_neg volume)
  ext i
  rw [PiLp.zero_apply,← Kinetic.current_coord]
  let f := fun y => V t y * (Kinetic.velocity y i * Kinetic.chargeTest e y)
  have eq : (f ∘ m) =ᵐ[Species.μ] (fun y => - f y) := by
    filter_upwards [v.values t ht,pm.quasiMeasurePreserving.ae (v.values t ht)] with y a b
    change V t (m y) = _ at b
    have h : Kinetic.velocity (m y) = -Kinetic.velocity y := by
      change Average.V (masses y.1) (-y.2) = - Average.V (masses y.1) y.2
      simp [Average.V,Collision.H]
    have j : V t (m y) = V t y :=
      b.trans ((v.radial y.1 t (-y.2) y.2 (norm_neg _)).trans a.symm)
    change V t (m y) * (Kinetic.velocity (m y) i * Kinetic.chargeTest e y) = -(V t y * _)
    rw [j,h,PiLp.neg_apply,neg_mul,mul_neg]
  have e := (pm.integral_comp' f).symm.trans (integral_congr_ae eq)
  rw [integral_neg] at e
  change (∫ y, f y ∂Species.μ) = 0
  linarith

namespace Realization

def fieldMass (ψ : ℝ × Space → ℝ) (x : ℝ × Space) :=
  ‖r.Y (projectLine x)‖ * ψ x

theorem driven_cost (v : r.Reference V χ) (ha : A ∈ Ioo 0 T)
    (w : RayWeight A ψ) (off : ∀ t x, x ∉ ball (0:Space) r.b → ψ (t,x) = 0)
    (i : Integrable (deviationMass ψ (density L r.g) V) (strip A)) :
    Weighs A (r.fieldMass ψ)
      (10*(A*(‖charges e‖ * ∫ x, deviationMass ψ (density L r.g) V x ∂strip A))) := by
  have le : Planar.slab A ≤ Planar.slab T :=
    Measure.prod_mono (Measure.restrict_mono (Ioc_subset_Ioc_right ha.2.le) le_rfl) le_rfl
  refine w.current ha.1.le r.solution.bounds.phase (ae_mono le r.solution.identify) ?_ ?_ i
  · have h : ∀ᵐ x ∂strip A, x.1 ∈ Ioc 0 A :=
      Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Ioc)
    exact h.mono fun _ hx => v.flow e ⟨hx.1.le,hx.2.trans ha.2.le⟩
  filter_upwards [ae_mono (strip_mono ha.2.le) r.broad] with x hx a
  exact hx (le_of_lt (mem_ball_zero_iff.mp (by_contra fun n => a (off x.1 x.2 n))))

end Realization

end Column

end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild
