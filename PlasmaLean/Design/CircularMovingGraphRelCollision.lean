/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphRelThermal

/-! # Incident momenta and energies for a physical D–T collision -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel

open MeasureTheory Set PlasmaLean.Contract
open scoped NNReal

open Fields
open scoped RealInnerProductSpace

namespace Collision

/-- Deuteron rest energy in keV. -/
def D := restEnergy Bosch.D

/-- Triton rest energy in keV. -/
def T := restEnergy Bosch.Tm

/-- Helium nucleus rest energy in keV. -/
def A := restEnergy Bosch.A

/-- Neutron rest energy in keV. -/
def N := restEnergy Bosch.N

/-- Total incoming rest energy in keV. -/
def M := D+T

/-- Reduced mass in units with light speed one. -/
def reduced := D*T/M

/-- Rest energy difference used throughout the event ledger. -/
theorem mass_defect : M-(A+N) = Q := rfl

/-- Bounds used in converting the laboratory momentum cutoffs. -/
theorem masses : 1875000 < D ∧ 1875000 < T ∧ M ∈ Ioo 4684534 4684535 ∧
    A ∈ Ioo 3727379 3727380 ∧ N ∈ Ioo 939565 939566 := by
  norm_num [M,D,T,A,N,restEnergy,Bosch.D,Bosch.Tm,Bosch.A,Bosch.N]

/-- All four central masses are positive. -/
theorem positive : 0 < D ∧ 0 < T ∧ 0 < A ∧ 0 < N := by
  obtain ⟨d,t,_,a,n⟩ := masses
  exact ⟨by linarith,by linarith,by linarith [a.1],by linarith [n.1]⟩

/-- The incoming mass sum is positive. -/
theorem M_pos : 0 < M := add_pos positive.1 positive.2.1

/-- Total relativistic energy of a momentum p, measured in keV. -/
def H (m : ℝ) (p : Space) := Real.sqrt (m^2+‖p‖^2)

/-- Lorentz factor for momentum divided by rest mass. -/
def gamma (u : Space) := Real.sqrt (1+‖u‖^2)

/-- Quadratic launch energy in scaled momentum coordinates. -/
def x (m : ℝ) (u : Space) := m*‖u‖^2/2

/-- True kinetic energy in scaled momentum coordinates. -/
def K (m : ℝ) (u : Space) := m*(gamma u-1)

/-- The scaled momentum convention recovers the actual lab energy. -/
theorem H_scaled {m : ℝ} (p : 0 < m) (u : Space) : H m (m • u) = m*gamma u := by
  rw [H,gamma,norm_smul,Real.norm_of_nonneg p.le,
    show m^2+(m*‖u‖)^2 = m^2*(1+‖u‖^2) by ring,
    Real.sqrt_mul (sq_nonneg _),Real.sqrt_sq p.le]

/-- The Lorentz factor lies on the mass shell. -/
theorem gamma_sq (u : Space) : gamma u ^ 2 = 1+‖u‖^2 := Real.sq_sqrt (by positivity)

/-- Positivity and the rest lower bound for the Lorentz factor. -/
theorem gamma_ge (u : Space) : 1 ≤ gamma u :=
  Real.le_sqrt_of_sq_le (by linarith only [sq_nonneg ‖u‖])

/-- All kinetic-energy estimates below start with the two individual 200 keV gates. -/
structure Incident where
  u : Space
  v : Space
  deuterium : x D u ≤ 200
  tritium : x T v ≤ 200

/-- A laboratory momentum cutoff in the unscaled coordinates implies the scaled one. -/
theorem x_scaled {m : ℝ} (hm : 0 < m) (p : Space) :
    x m (m⁻¹ • p) = ‖p‖^2/(2*m) := by
  rw [x,norm_smul,Real.norm_of_nonneg (inv_pos.mpr hm).le]
  field_simp

/-- Start directly with two lab momenta and the incident quadratic windows. -/
def incident (p q : Space) (hp : ‖p‖^2/(2*D) ≤ 200) (hq : ‖q‖^2/(2*T) ≤ 200) : Incident :=
  ⟨D⁻¹ • p,T⁻¹ • q,(x_scaled positive.1 p).trans_le hp,(x_scaled positive.2.1 q).trans_le hq⟩

/-- The individual gates imply a common small ball in scaled momentum. -/
theorem incident_ball {m : ℝ} (hm : 1875000 < m) {u : Space} (gate : x m u ≤ 200) :
    ‖u‖^2 ≤ 0.000214 := by
  unfold x at gate
  linarith only [gate,mul_le_mul_of_nonneg_right hm.le (sq_nonneg ‖u‖)]

/-- The relativistic kinetic energy falls below the quadratic one by a controlled
amount. The bound is per incident particle. -/
theorem kinetic_gate {m : ℝ} (hm : 1875000 < m) {u : Space} (gate : x m u ≤ 200) :
    0 ≤ K m u ∧ K m u ≤ x m u ∧ x m u-K m u < 0.011 := by
  have p : 0 < m := by linarith
  have low : 0 ≤ K m u := mul_nonneg p.le (sub_nonneg.mpr (gamma_ge u))
  have eq : 2*m*(x m u-K m u) = K m u ^ 2 := by
    unfold x K
    linarith only [congrArg (fun y : ℝ => m^2*y) (gamma_sq u)]
  have l : 0 ≤ x m u-K m u := nonneg_of_mul_nonneg_right (eq.ge.trans' (sq_nonneg _))
    (by positivity)
  refine ⟨low,sub_nonneg.mp l,?_⟩
  have z := pow_le_pow_left₀ low ((sub_nonneg.mp l).trans gate) 2
  linarith only [eq,z,mul_le_mul_of_nonneg_right hm.le l]

namespace Incident

variable (i : Incident)

/-- Incident lab three-momenta. -/
def pD := D • i.u

/-- Triton lab three-momentum. -/
def pT := T • i.v

/-- Total incoming momentum. -/
def P := i.pD+i.pT

/-- Quadratic kinetic energy sum. -/
def X := x D i.u+x T i.v

/-- True incident kinetic energy. -/
def I := K D i.u+K T i.v

/-- Total energy in the laboratory frame. -/
def lab := M+i.I

/-- Classical relative energy used for the Gaussian comparison. -/
def E₀ := reduced*‖i.u-i.v‖^2/2

/-- The complementary classical energy of collective motion. -/
def Z := i.X-i.E₀

/-- Invariant mass of the incident pair. -/
def W := Real.sqrt (i.lab^2-‖i.P‖^2)

/-- Relative kinetic energy in the center frame. -/
def E := i.W-M

/-- The dimensionless invariant difference. -/
def d := ‖i.u-i.v‖^2-(gamma i.u-gamma i.v)^2

/-- The lab sum uses both exact mass shells. -/
theorem lab_eq : i.lab = H D i.pD + H T i.pT := by
  rw [pD,pT,H_scaled positive.1,H_scaled positive.2.1,lab,I,M,K,K]
  ring

/-- Bounds on lab kinetic energy and the total quadratic deficit. -/
theorem lab_bounds : i.I ∈ Icc 0 400 ∧ i.X ≤ 400 ∧ i.X-i.I ∈ Ico 0 0.022 := by
  obtain ⟨p,u,d⟩ := kinetic_gate masses.1 i.deuterium
  obtain ⟨q,v,e⟩ := kinetic_gate masses.2.1 i.tritium
  unfold X I
  refine ⟨⟨add_nonneg p q,?_⟩,?_,⟨?_,?_⟩⟩ <;> linarith only [u,v,d,e,i.deuterium,i.tritium]

end Incident

end Collision

end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel
