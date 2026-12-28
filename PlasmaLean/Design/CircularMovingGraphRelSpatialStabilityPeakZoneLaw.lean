/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialStabilityPeakZoneGain

/-! # Pointwise inventory dynamics using only the fuel ceiling -/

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

variable {a : Preparation} {c N t : ℝ} {z : Zone a c N}

open Kernel.Local.Reaction Pulse.Exterior

namespace Inventory

variable (p : Inventory z)

variable {P : Parameters} {s : Transfer.Sensors}

open Rel.Transfer (Sensors)
variable {A N₀ R : ℝ} {pa : 0 ≤ A}

/-- The sensor is used to justify the identity on this compact trajectory.
Its radius and amplitude ceiling do not enter the final formula. -/
theorem current_law (hc : P.c = c) (hq : P.q = 0.01) (ht : t ∈ Ioo 0 10)
    (j : Ceiling fuels P.A (p.cell t)) :
    ∃ s : Sensors, ∀ᵐ y ∂Species.μ,
      dt p.profile t y = (s.theta a.p).value t (p.cell t) * net P (p.cell t) y +
        (s.gain a.p P t (p.cell t) y - Sensors.shift P * p.cell t y) := by
  obtain ⟨M,R,b⟩ := p.cover
  have m : 0 ≤ M := (b.density t (Ioo_subset_Icc_self ht) (0,0)).1.trans
    (b.density t (Ioo_subset_Icc_self ht) (0,0)).2
  let F := max R (Collision.A+7000)
  let s := Sensors.radial M m F (le_max_right ..)
  have u : Box s.v.M (p.cell t) := by
    filter_upwards [p.cell_ae t] with y w
    rw [w]
    exact b.density t (Ioo_subset_Icc_self ht) y
  have g : ∀ᵐ y ∂Species.μ, s.v.χ y.2 * p.cell t y = p.cell t y := by
    filter_upwards [p.cell_ae t] with y w
    by_cases k : y.2 ∈ closedBall (0:Space) R
    · have l : s.v.χ y.2 = 1 := Rel.Transfer.Window.outer_plateau M m F y.2
        ((mem_closedBall_zero_iff.mp k).trans (le_max_left ..))
      rw [l,one_mul]
    rw [w,b.support t (Ioo_subset_Icc_self ht) y k,mul_zero]
  have ce := combined_eq P (s.theta a.p) (Sensors.shift P) j (s.gain a.p P) t
  have re := s.raw_eq a.p P u j rfl g
  have i := (L1.integrable_coeFn (combined P (s.theta a.p) (s.gain a.p P) t (p.cell t))).sub
    ((L1.integrable_coeFn (p.cell t)).const_mul (P.loss + Sensors.shift P))
  have l : Integrable (Rel.Transfer.rawLaw a.p P (p.cell t)) Species.μ := by
    apply i.congr
    filter_upwards [ce,s.law_eq a.p P t u,re] with y d e f
    exact d.trans (e.trans f)
  refine ⟨s,?_⟩
  filter_upwards [p.derivative ht l (p.tested hc hq (Ioo_subset_Icc_self ht)),
    s.law_eq a.p P t u,re,(physical_fuels P j le_rfl).net] with y v e f n
  exact v.trans (f.symm.trans (e.symm.trans (by rw [n]; rfl)))

end Inventory
end Column
end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild
