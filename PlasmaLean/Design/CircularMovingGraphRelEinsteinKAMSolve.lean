/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelEinsteinKAMPair

/-! # Certified cancellation and the calibrated pressure cost -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
open Bath.Burn Bath.Burn.Rel Rel.Mild CoilControl
open Rel.Kernel.Local.Reaction (Parameters)
open Rel.Transfer (Sensors)
open Fields MeasureTheory Set Filter Topology Metric Flight Flight.Species
open Pulse Cuts PhaseData
open Burn.Operating hiding I Layer SpatialLedger SpatialErrors


open Spatial Stress Forms Contract Design.RationalStellarator PolynomialField
open Rel.Kernel Vacuum Bath.Burn.Retain MeteredRun
open scoped NNReal RealInnerProductSpace
open scoped ContDiff ENNReal


namespace KAMCost

open PlasmaLean.Circular.CoilControl.Newton

variable {U V : ℝ → ℝ → ℝ} {Ω : Set Space} {F G : Space → Space}
    {η t a b β L : ℝ}

/-- The invocation of ReturnData.solve at the calibrated pressures,
retaining the pressure cost of that proof. This bound depends on the
analytic certificate and does not follow from cancellation alone. -/
theorem solve (d : ReturnData U V Ω G η t a b β) (hp : 0 < η)
    (ha : a ∈ retained η 3) (hb : b ∈ retained η 3)
    (vf : VacuumField domain F) (vg : VacuumField Ω (L • G))
    (tf : ∀ y, ∃ v, fderiv ℝ (torusMap U V) y v = F (torusMap U V y))
    (tg : ∀ y, ∃ v, fderiv ℝ (torusMap U V) y v = (L • G) (torusMap U V y))
    (pl : 0 < L)
    (ji : ∀ y, ‖(L • G) (torusMap U V y)‖^2 = ‖F (torusMap U V y)‖^2 +
      2*pulsePermeability*(512696.52288-461426.870592))
    (eq : L^2*t = pulsePermeability*(461426.870592-0)) :
    CancellingReturn U V Ω F G L pulsePermeability 512696.52288 461426.870592 0 a b β ∧
      Certified L ∧ 5.6e18 < L ∧ 3.9e17 < magneticUnit Gyro.epsVac * (L/2) := by
  have c : Certified L := ⟨U,V,Ω,G,η,t,a,b,β,hp,ha,hb,d,eq⟩
  exact ⟨d.solve hp ha hb vf vg tf tg pulsePermeability_pos ji eq,c,c.floor pl⟩

/-- Quantitative gap between the nominal pressure drop at a moderate
reference amplitude and the admissible size of an analytic correction. -/
theorem required_reduction (pl : 0 < L) (le : L ≤ 11000)
    (eq : L^2*t = pulsePermeability*(461426.870592-0))
    {res : ℝ} (h : ReturnData U V Ω G η res a b β) (p : 0 < η)
    (ha : a ∈ retained η 3) (hb : b ∈ retained η 3) :
    2e-7 < t ∧ 2e29 * |res| < t := by
  have e : L^2*t = 28.8 := eq.trans (by norm_num [pulsePermeability,pressureUnit,Fusion.keV])
  have i : 2e-7 < t := by
    apply lt_of_mul_lt_mul_left _ (sq_nonneg L)
    linarith only [pow_le_pow_left₀ pl.le le 2,e]
  exact ⟨i,by linarith only [i,return_limit h p ha hb]⟩


end KAMCost
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
