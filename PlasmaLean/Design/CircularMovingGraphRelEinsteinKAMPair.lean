/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelEinsteinKAMDrop

/-! # Calibrated field cost of the outer pressure-jump proof -/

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

open Conduction
variable {L t m M β η a b D C r R ξ x y : ℝ} {S T : MetricSheet t m M β}

/-- Any return certificate using the existing analytic pressure-jump
plan has this cost at the nominal shell pressure. No current threshold
or amplitude request is assumed. -/
theorem calibrated (p : 0 < L)
    (jump : L^2*t = pulsePermeability*(461426.870592-0))
    (cost : 1.1e36 * |t| ≤ 1) :
    5.6e18 < L ∧ 3.9e17 < magneticUnit Gyro.epsVac * (L/2) := by
  have e : L^2*t = 28.8 := jump.trans (by norm_num [pulsePermeability,pressureUnit,Fusion.keV])
  have b : 1.1e36 * t ≤ 1 :=
    (mul_le_mul_of_nonneg_left (le_abs_self _) (by norm_num)).trans cost
  have r := mul_le_mul_of_nonneg_left b (sq_nonneg L)
  have l : 5.6e18 < L := by
    by_contra! h
    linarith only [e,r,pow_le_pow_left₀ p.le h 2]
  exact ⟨l,by linarith only [l,mul_lt_mul_of_pos_right magnetic_scale p]⟩

/-- A single admissible comparison is already sufficient. -/
theorem pair_floor (h : S.PreparedPair T D C r R ξ x y) (p : 0 < L)
    (jump : L^2*t = pulsePermeability*(461426.870592-0)) :
    5.6e18 < L ∧ 3.9e17 < magneticUnit Gyro.epsVac * (L/2) :=
  calibrated p jump (prepared_limit h).2

/-- These are the inputs of the analytic return step before it
forgets the Newton estimates and produces the geometric shell. -/
def Certified (L : ℝ) : Prop :=
  ∃ U V Ω G η t a b β, 0 < η ∧ a ∈ retained η 3 ∧ b ∈ retained η 3 ∧
    ReturnData U V Ω G η t a b β ∧ L^2*t = pulsePermeability*(461426.870592-0)

theorem Certified.floor (h : Certified L) (p : 0 < L) :
    5.6e18 < L ∧ 3.9e17 < magneticUnit Gyro.epsVac * (L/2) := by
  obtain ⟨U,V,Ω,G,η,t,a,b,β,pe,ha,hb,d,j⟩ := h
  exact calibrated p j (return_limit d pe ha hb)

theorem Certified.of_jump {U V : ℝ → ℝ → ℝ} {Ω : Set Space} {G : Space → Space}
    {u : ℝ} (h : ReturnData U V Ω G η (t-u^3) a b β)
    (p : 0 < η) (ha : a ∈ retained η 3) (hb : b ∈ retained η 3)
    (inner : L^2*u^3 = pulsePermeability*(512696.52288-461426.870592))
    (outer : L^2*t = pulsePermeability*(512696.52288-0)) :
    Certified L :=
  ⟨U,V,Ω,G,η,t-u^3,a,b,β,p,ha,hb,h,by linarith only [inner,outer]⟩


end KAMCost
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
