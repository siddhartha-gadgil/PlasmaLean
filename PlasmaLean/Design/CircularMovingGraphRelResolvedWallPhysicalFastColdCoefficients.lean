/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedWallPhysicalFastColdStocks

/-! # The two dipoles need different momentum cutoffs -/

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

/-- The warm pressure in each fuel is at most fifteen. Cooling changes
this only through a pressure denominator whose kinetic part is ≤ 200 keV. -/
theorem cold_ion_bound (s : Matched.Seed)
    (g : ∀ᵐ p ∂s.law, shellK s.mass p ≤ 200) (m : 1875000 ≤ s.mass)
    (a : Layer.R s.law s.mass 1 ≤ 15) (t : l ∈ Icc (0:ℝ) 1) :
    Layer.R s.law s.mass l ≤ 15.01 := by
  have i := (moment_bounds s t g).2.1
  have e := (moment_bounds s (l:=1) ⟨zero_le_one,le_rfl⟩ g).2.2
  have j := mul_le_mul_of_nonneg_left a (show 0 ≤ s.mass + 200 from by linarith)
  apply le_of_mul_le_mul_left _ s.mass_pos
  linarith only [i,e,j,m]

theorem moment_ratios (z : Zone a c N) (h : l ∈ Icc (0:ℝ) 1) :
    let k := (calibrated z).moments l
    k.total ≤ 1.89 * k.RE ∧ 2 * k.AE * 40000 ≤ 100 * k.AD := by
  let m := calibrated z
  have h₀ : (1:ℝ) ∈ Icc (0:ℝ) 1 := ⟨zero_le_one,le_rfl⟩
  have d : 1875000 ≤ m.D.mass := Collision.masses.1.le
  have t : 1875000 ≤ m.T.mass := Collision.masses.2.1.le
  have e : m.E.mass ≤ 511 := Rel.mass_bounds.2.1.le
  have i : (m.moments 1).total = 32 := calibrated_total z
  obtain ⟨u,v⟩ := initial_ion_moments z
  have j : Layer.R m.E.law m.E.mass 1 ∈ Icc (17:ℝ) 18 := by
    unfold Moments.total at i
    change Layer.R m.D.law m.D.mass 1 ∈ _ at u
    change Layer.R m.T.law m.T.mass 1 ∈ _ at v
    change (Layer.R m.D.law m.D.mass 1 + Layer.R m.T.law m.T.mass 1)/2 +
      Layer.R m.E.law m.E.mass 1 = 32 at i
    constructor <;> linarith only [i,u.1,u.2,v.1,v.2]
  constructor
  · have r := cold_ion_bound m.D (cold_deuterium z) d u.2 h
    have w := cold_ion_bound m.T (cold_tritium z) t v.2 h
    have y := (moment_bounds m.E h (cold_electron z)).1
    change (Layer.R m.D.law m.D.mass l + Layer.R m.T.law m.T.mass l)/2 +
      Layer.R m.E.law m.E.mass l ≤ 1.89 * Layer.R m.E.law m.E.mass l
    linarith only [r,w,y,j.1]
  have x := (moment_bounds m.D h₀ (cold_deuterium z)).2.1
  have y := (moment_bounds m.E h₀ (cold_electron z)).2.2
  have r : (1875000:ℝ) * 14 ≤ Layer.A m.D.law :=
    (mul_le_mul d u.1 (by norm_num) m.D.mass_pos.le).trans x
  have w : Layer.A m.E.law ≤ (511+55)*18 := y.trans
    (mul_le_mul (add_le_add_left e 55) j.2 (m.E.R_pos _).le (by norm_num))
  change 2 * Layer.A m.E.law * 40000 ≤ 100 * Layer.A m.D.law
  linarith only [r,w]

end Width

end WallPhysical
end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
