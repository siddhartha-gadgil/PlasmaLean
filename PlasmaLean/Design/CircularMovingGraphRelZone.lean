/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelRelax
public import PlasmaLean.Design.CircularMovingGraphRelIsotropic
public import PlasmaLean.Design.CircularMovingGraphRelSurviveBounds
public import PlasmaLean.Design.CircularMovingGraphRelLedger

/-! # One homogeneous trajectory with all charged inventories and physical energy -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel

open MeasureTheory Set PlasmaLean.Contract
open scoped NNReal

open Fields Real
open scoped RealInnerProductSpace

namespace Kernel

open PlasmaLean.Circular.Construction.Flow.Persist.Burn

/-- The same radial launch and controller profiles are used at both densities. -/
structure Preparation where
  θ : ℝ
  ht : θ ∈ Icc 15 15.01
  fuel : Launch (law ht) (capped θ)
  p : Calibrated

theorem preparation_exists : Nonempty Preparation := by
  obtain ⟨θ,h,l,_⟩ := calibrated
  obtain ⟨p⟩ := Rel.calibrated
  exact ⟨⟨θ,h,l,p⟩⟩

/-- Homogeneous solutions, with reaction scale determined by the density. -/
structure Zone (a : Preparation) (c N : ℝ) where
  fit : c ∈ Icc 52000 52002
  density : N ∈ Icc 0.9 1
  u : ℝ → Space → ℝ
  v : ℝ → Space → ℝ
  d : Depletion (law a.ht) (law a.ht) (0.01*N) 10 (kernel c a.θ) u v
  s : Stocks (rates fit a.ht d)

variable {a : Preparation} {c N t : ℝ}

theorem Preparation.zone (a : Preparation) (b : c ∈ Icc 52000 52002) (h : N ∈ Icc 0.9 1) :
    Nonempty (Zone a c N) := by
  have e : 0.01*N ∈ Icc 0.009 0.01 := by constructor <;> linarith only [h.1,h.2]
  obtain ⟨u,v,d⟩ := depletion_exists b a.ht e
  obtain ⟨s⟩ := stocks_exist (rates b a.ht d)
  exact ⟨⟨b,h,u,v,d,s⟩⟩

namespace Zone
variable (z : Zone a c N)

def control : Control :=
  ⟨_,z.s,a.p,launchFuel a.ht,N,(launch_bounds a.ht a.fuel).1,z.density⟩

def flux := spent (law a.ht) (law a.ht) (0.01*N) (kernel c a.θ) z.u z.v
def neutron := z.flux (neutronMean a.θ isotropic Subtype.val)
def loss := z.flux (incidentK a.θ)
def fuel := fuelStock a.ht z.u z.v
def thermal := thermalStock z.s z.fuel z.control.k
def total := chargedAndNeutrons z.s z.fuel z.control.k z.neutron

/-- This book has actual kinetic, pressure and radiation rates from the
same pair law, electron solution and product trajectories. -/
theorem book : Book z.s z.fuel z.control.k z.neutron z.loss z.control.B z.control.C :=
  ledger z.s z.d (fun _ _ => rfl) (fun _ _ => rfl) measurable_subtypeVal
    isotropic_unit isotropic_center (fun _ h => (z.control.electron_balance h).hasDerivWithinAt)
    z.control.continuous_B z.control.continuous_C

theorem initial_fuel : z.fuel 0 = launchKinetic a.ht := by
  simp only [fuel,fuelStock,fuelEnergy,z.d.init₁,z.d.init₂,mul_one,launchKinetic]
  ring

theorem initial : z.thermal 0 < 49.316 := by
  rw [thermal,thermalStock,z.s.zb,z.s.zf,z.initial_fuel,Control.k,z.control.launch]
  simp only [sub_zero,mul_zero,add_zero]
  exact (z.control.readout (t := 0) (by constructor <;> norm_num)).preparation
    a.p.electrons.1 a.p.electrons.2.1 (launch_bounds a.ht a.fuel).2.2

theorem gain_pair :
    16.398 < 17589*z.s.burn 10/50 ∧ 17589*z.s.burn 10/50 < Q*z.s.burn 10/50 := by
  have b := (deposits z.fit a.ht z.d z.s).1
  have h : 0 < z.s.burn 10 := by linarith only [b]
  exact ⟨b,div_lt_div_of_pos_right
    (mul_lt_mul_of_pos_right (by linarith only [Q_bounds.1]) h) (by norm_num)⟩

theorem deposit (h : t ∈ Icc 0 10) :
    0.0111*t ≤ 3500*z.s.burn t - ∫ u in (0:ℝ)..t, 3*z.s.energy u :=
  (deposits z.fit a.ht z.d z.s).2 _ h

theorem fuels (h : t ∈ Icc 0 10) : fuelCount a.ht z.u t = 1/2-z.s.burn t ∧
    fuelCount a.ht z.v t = 1/2-z.s.burn t := by
  rw [z.s.events h]
  exact fuel_counts a.ht z.d h

theorem remaining (h : t ∈ Icc 0 10) :
    survivorU a.ht z.u z.v t = launchFuel a.ht-z.s.lost t := by
  rw [z.s.removal h]
  exact fuel_residual a.ht z.d h

/-- Pressure of the actual remaining fuels, slow ash and electron mixture,
including the pressure reservoir of fast alphas. -/
theorem pressure (h : t ∈ Icc 0 10) :
    survivorU a.ht z.u z.v t + a.p.ash.pressure*z.control.ash t +
      (z.control.profile h).pressure + z.s.weight t = 48 := by
  rw [z.remaining h,(z.control.values h).1]
  change launchFuel a.ht-z.s.lost t + a.p.ash.pressure*z.control.ash t +
    (48-launchFuel a.ht+z.s.lost t-z.s.weight t-a.p.ash.pressure*z.control.ash t) +
    z.s.weight t = 48
  ring

/-- Ion contribution to the physical velocity diagnostic. -/
def ion (t : ℝ) := survivorV a.ht z.u z.v t + a.p.ash.velocity*z.control.ash t

theorem observation (h : t ∈ Icc 0 10) :
    Observation 1875000 200 (z.control.readout h).ions (z.ion t) := by
  have x := survivor_observation a.ht z.d h
  have y := a.p.helium.2.1
  have p : 0 ≤ z.control.ash t := (z.control.readout h).retained.1
  have i : (z.control.readout h).ions =
      survivorU a.ht z.u z.v t+a.p.ash.pressure*z.control.ash t := by
    rw [z.remaining h]
    rfl
  rw [i,ion]
  refine ⟨add_nonneg x.nonneg (mul_nonneg y.nonneg p),
    add_le_add x.upper (mul_le_mul_of_nonneg_right y.upper p),?_⟩
  linarith only [x.deficit,mul_le_mul_of_nonneg_right y.deficit p,
    mul_nonneg a.p.helium.2.2.1 p]

/-- The true physical velocity observations, distinct from pressure and
kinetic energy. This estimate concerns the uncentred radial moments. -/
theorem K6 (h : t ∈ Icc 0 10) :
    10.43 < 2/3*(z.control.profile h).velocity ∧
    2/3*(z.control.profile h).velocity < 2*30.1/3 ∧
    38.35 < z.ion t+(z.control.profile h).velocity := by
  obtain ⟨_,_,l,k⟩ := a.p.electrons
  have r : 10.43 < 2/3*(z.control.profile h).velocity ∧
      38.35 < z.ion t+(z.control.profile h).velocity := by
    rw [(z.control.values h).2.2]
    exact (z.control.readout h).diagnostics l k (z.observation h)
  refine ⟨r.1,?_,r.2⟩
  have o := (z.control.profile h).observation (by norm_num : (0:ℝ) < 510) mass_bounds.1.le
  have w := (z.control.u_range h).2
  change z.control.u t ≤ 30.035-z.s.weight t at w
  have i : (z.control.profile h).velocity ≤ (z.control.profile h).pressure := o.upper
  rw [(z.control.values h).1] at i
  linarith only [w,i,(z.s.transferred h).1]

end Zone

end Kernel
end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel
