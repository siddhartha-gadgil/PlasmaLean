/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphRelSurviveVelocity

/-! # The common survivor pressure, count and physical temperature estimates -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel

open MeasureTheory Set PlasmaLean.Contract
open scoped NNReal

open Fields Real
open scoped RealInnerProductSpace

namespace Kernel

open PlasmaLean.Circular.Construction.Flow.Persist.Burn

variable {θ c q t : ℝ} {u v : ℝ → Space → ℝ}
    (hc : c ∈ Icc 52000 52002) (ht : θ ∈ Icc (15:ℝ) 15.01)
    (d : Depletion (law ht) (law ht) q 10 (kernel c θ) u v)

include d

/-- Pressure and velocity observations of both surviving fuels together. -/
theorem survivor_observation (h : t ∈ Icc (0:ℝ) 10) :
    Observation 1875000 200 (survivorU ht u v t) (survivorV ht u v t) := by
  have a := one_observation ht (m := Bosch.D) Collision.masses.1
    (d.du t h).1 (d.fraction h)
  have b := one_observation ht (m := Bosch.Tm) Collision.masses.2.1
    (d.dv t h).1 (d.flip.fraction h)
  refine ⟨add_nonneg a.nonneg b.nonneg,add_le_add a.upper b.upper,?_⟩
  unfold survivorU survivorV
  linarith only [a.deficit,b.deficit]

include hc

/-- The same calibrated, fully depleting fuel pair meets the individual
physical velocity temperature and count margins and the joint pressure test. -/
theorem survivor_bounds (a : Launch (law ht) (capped θ)) (h : t ∈ Icc (0:ℝ) 10) :
    Observation 1875000 200 (survivorU ht u v t) (survivorV ht u v t) ∧
    fuelCount ht u t ∈ Ioc (0.4348:ℝ) 0.5 ∧
    fuelCount ht v t ∈ Ioc (0.4348:ℝ) 0.5 ∧
    fuelTemp ht Bosch.D u t ∈ Ioo (2*17/3:ℝ) 17.25 ∧
    fuelTemp ht Bosch.Tm v t ∈ Ioo (2*17/3:ℝ) 17.25 := by
  obtain ⟨r,s⟩ := count_bounds ht d hc h
  exact ⟨survivor_observation ht d h,r,s,
    one_temperature ht a (by norm_num [Bosch.D]) Collision.masses.1
      (d.du t h).1 (d.fraction h) r.1,
    one_temperature ht a (by norm_num [Bosch.Tm]) Collision.masses.2.1
      (d.dv t h).1 (d.flip.fraction h) s.1⟩

end Kernel

end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel
