/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedWallPhysicalFastColdFourth

/-! # A certified spectral budget valid at every cold scale -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
open Fields MeasureTheory Set Filter Topology Metric
open Bath.Burn Bath.Burn.Rel
open scoped NNReal ENNReal ContDiff RealInnerProductSpace

open Layer
namespace Matched
open PhaseData CoilControl CoilControl.SmoothBoundary CurvedFace Dilute.FirstFlux
open Fields.QSRank Vacuum RelBackground
open scoped Classical

namespace Resolved
open Kernel Flight Flight.Species Rel.Mild MaxwellGroup
open Pulse Pulse.Exterior Column Mollifier
open scoped Pointwise

namespace WallPhysical
namespace Width
variable {τ β c w Λ L M e : ℝ} {v : Device τ β}
    {x : Zone v.a c 1} {y : Zone v.a c 0.9}
    {u : Traces v} {J : Gaps u} {W : Set Space}
    {r R Rₘ C K P q l η : ℝ} {j : Space} {S : Ray.MatrixField}
    {D : ℝ → Ray.MatrixField}
    {a : Preparation} {N : ℝ} {z : Zone a c N}

open InnerProductSpace Mollifier.Residual

theorem ion_floor (z : Zone a c N) :
    ((calibrated z).moments 1).RD ≥ 14.99 ∧
    ((calibrated z).moments 1).RT ≥ 14.99 := by
  have h : (0:ℝ) ∈ Icc 0 10 := by norm_num
  obtain ⟨d,t⟩ := fuel_laws a.ht z.d h
  obtain ⟨u,_,_⟩ := one_launch a.ht a.fuel (by norm_num [Bosch.D] : 0 < Bosch.D) Collision.masses.1
  obtain ⟨y,_,_⟩ := one_launch a.ht a.fuel (by norm_num [Bosch.Tm] : 0 < Bosch.Tm)
    Collision.masses.2.1
  change Layer.R (ENNReal.ofReal 2 • survivorLaw a.ht Bosch.D z.u 0) Collision.D 1 ≥ 14.99 ∧
    Layer.R (ENNReal.ofReal 2 • survivorLaw a.ht Bosch.Tm z.v 0) Collision.T 1 ≥ 14.99
  rw [scale_R _ _ _ zero_le_two,scale_R _ _ _ zero_le_two,pressure_R,pressure_R,d.moment,t.moment]
  simp only [Burn.fuelEnergy,z.d.init₁,z.d.init₂,mul_one]
  constructor <;> linarith only [u,y]

theorem fourth_floor (z : Zone a c N) (h : l ∈ Icc (0:ℝ) 1) :
    630000000 ≤ ((calibrated z).moments l).Q := by
  let m := calibrated z
  obtain ⟨d,t⟩ := ion_floor z
  have f := ion_fourth m.D l (d.trans (moment_bounds m.D h (cold_deuterium z)).1)
  have g := ion_fourth m.T l (t.trans (moment_bounds m.T h (cold_tritium z)).1)
  have i : 1875000 ≤ m.D.mass := Collision.masses.1.le
  have j : 2800000 ≤ m.T.mass := by
    change 2800000 ≤ Collision.T
    norm_num [Collision.T,restEnergy,Bosch.Tm]
  change 630000000 ≤ (Layer.R₂ m.D.law m.D.mass l + Layer.R₂ m.T.law m.T.mass l)/2 +
    Layer.R₂ m.E.law m.E.mass l
  linarith only [f,g,i,j,m.E.R₂_pos l]

theorem current_moments (z : Zone a c N) (h : l ∈ Icc (0:ℝ) 1) :
    let k := (calibrated z).moments l
    k.total ≤ 35 ∧ 2 * k.AE * 27500 ≤ 25 * k.AD := by
  let m := calibrated z
  have h₀ : (1:ℝ) ∈ Icc (0:ℝ) 1 := ⟨zero_le_one,le_rfl⟩
  have d : 1875000 ≤ m.D.mass := Collision.masses.1.le
  have t : 1875000 ≤ m.T.mass := Collision.masses.2.1.le
  have e : m.E.mass ≤ 511 := Rel.mass_bounds.2.1.le
  obtain ⟨u,v⟩ := initial_ion_moments z
  have j : Layer.R m.E.law m.E.mass 1 ≤ 18 := by
    have i : (m.moments 1).total = 32 := calibrated_total z
    change (m.moments 1).RE ≤ 18
    unfold Moments.total at i
    change (m.moments 1).RD ∈ _ at u
    change (m.moments 1).RT ∈ _ at v
    linarith only [i,u.1,v.1]
  have x := (moment_bounds m.D h₀ (cold_deuterium z)).2.1
  have y := (moment_bounds m.E h₀ (cold_electron z)).2.2
  have r : (1875000:ℝ) * 14 ≤ Layer.A m.D.law :=
    (mul_le_mul d u.1 (by norm_num) m.D.mass_pos.le).trans x
  have w : Layer.A m.E.law ≤ (511+55)*18 := y.trans
    (mul_le_mul (add_le_add_left e 55) j (m.E.R_pos _).le (by norm_num))
  constructor
  · have b := cold_ion_bound m.D (cold_deuterium z) d u.2 h
    have c := cold_ion_bound m.T (cold_tritium z) t v.2 h
    have a := ((mul_le_mul_of_nonneg_right
      (show 510 ≤ m.E.mass from Rel.mass_bounds.1.le) (m.E.R_pos l).le).trans
      (moment_bounds m.E h (cold_electron z)).2.1).trans w
    change (Layer.R m.D.law m.D.mass l + Layer.R m.T.law m.T.mass l)/2 +
      Layer.R m.E.law m.E.mass l ≤ 35
    linarith only [b,c,a]
  change 2 * Layer.A m.E.law * 27500 ≤ 25 * Layer.A m.D.law
  linarith only [r,w]

end Width

end WallPhysical
end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
