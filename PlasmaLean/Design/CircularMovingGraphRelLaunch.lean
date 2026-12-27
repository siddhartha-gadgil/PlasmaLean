/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphRelKernelCut
public import PlasmaLean.Design.CircularMovingGraphBurnSpreadGaussian

/-! # Physical alpha energy and its Gaussian comparison on the accepted support -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel

open MeasureTheory Set PlasmaLean.Contract
open scoped NNReal

open Fields Real
open scoped RealInnerProductSpace

namespace Kernel

/-- Gaussian centre energy on the same draws as the majorant. -/
def Z (θ : ℝ) := comE Bosch.D Bosch.Tm θ

/-- The directional mean alpha energy formula as a lab-frame observable. -/
def labMean (p : Space × Space) :=
  let f := Collision.labFrame p
  Collision.h f.W - Collision.A + Collision.h f.W / f.W * (f.U-f.W)

/-- Clipping gives a globally bounded measurable extension and leaves every
accepted event unchanged. -/
def H (θ : ℝ) (p : Space × Space) := max 3560 (min 3900 (labMean (momenta θ p)))

/-- Mean alpha excess over the 3500 keV reference. -/
def ξ (θ : ℝ) (p : Space × Space) := H θ p-3500

/-- Fixed centre for the second-moment estimate, in keV of excess. -/
def pivot (θ : ℝ) := 60.86+0.204*45+0.797*(3*θ/2)

/-- Linear comparison in the independent Gaussian energies. -/
def affineMean (θ : ℝ) (p : Space × Space) := 60.86+0.204*E₀ θ p+0.797*Z θ p

variable {θ c : ℝ} {p : Space × Space}

/-- Classical kinetic energy decomposes into two independent nonnegative parts. -/
theorem decomposition (pt : 0 < θ) (z : Space × Space) :
    E₀ θ z + Z θ z = X θ z := by
  have d : 0 < Bosch.D := by norm_num [Bosch.D]
  have t : 0 < Bosch.Tm := by norm_num [Bosch.Tm]
  have r {m : ℝ} (hm : 0 < m) (v : Space) :
      m*‖(√(m/θ))⁻¹ • v‖^2 = energyAt θ v := by
    rw [norm_smul,Real.norm_eq_abs,mul_pow,sq_abs,inv_pow,Real.sq_sqrt (by positivity)]
    unfold energyAt
    field_simp
  exact (kinetic_sum d t (physicalPair Bosch.D Bosch.Tm θ z)).trans
    (congrArg₂ (·+·) (r d z.1) (r t z.2))

/-- Clipped directional energy is measurable on the product of independent draws. -/
theorem H_measurable (θ : ℝ) : Measurable (H θ) := by
  unfold H labMean Collision.labFrame Collision.Frame.fromLab Collision.h
  unfold momenta scaled Collision.H
  dsimp only
  fun_prop

/-- All extensions away from the accepted support use the same energy interval. -/
theorem H_range (θ : ℝ) (p : Space × Space) : H θ p ∈ Icc (3560:ℝ) 3900 :=
  ⟨le_max_left _ _, max_le (by norm_num) (min_le_left _ _)⟩

/-- The laboratory formula gives exactly the directional average. -/
theorem labMean_eq (i : Collision.Incident) : labMean (i.pD,i.pT) = i.alphaMean := by
  have a : Collision.labFrame (i.pD,i.pT) = i.frame :=
    Collision.Frame.eq_of_lab _ _ rfl i.lab_eq.symm
  rw [labMean,a]
  change _ + _ * (i.lab-i.W) = _
  rw [show i.lab-i.W = i.I-i.E by unfold Collision.Incident.lab Collision.Incident.E; ring]
  rfl

/-- Comparison with the classical independent energy coordinates on every
accepted incident pair. This also verifies that clipping is inert. -/
theorem physical_mean (i : Collision.Incident) (a : i.Accepted) :
    i.alphaMean ∈ Icc (3560:ℝ) 3900 ∧
    i.alphaMean-3500-(60.86+0.204*i.E₀+0.797*i.Z) ∈ Icc (-0.4:ℝ) 0.025 := by
  obtain ⟨l,u⟩ := i.mean_bounds a
  obtain ⟨e,z,b⟩ := i.comparison a
  obtain ⟨p,q⟩ := abs_lt.mp b
  obtain ⟨s,t⟩ := i.energy_ratio
  have y := i.center.2.2
  exact ⟨⟨by linarith only [l,a.1,y.1],by linarith only [u,a.2,y.2]⟩,
    ⟨by linarith only [l,p,s,e.2,y.2],by linarith only [u,q,t,e.1,y.1]⟩⟩

/-- A nonzero event has the stated physical mean, and the clipped observable
has the affine comparison with a uniform two-sided remainder. -/
theorem H_active (pt : 0 < θ) (nz : kernel c θ p ≠ 0) :
    (∃ i : Collision.Incident, i.Accepted ∧ momenta θ p = (i.pD,i.pT) ∧ H θ p = i.alphaMean) ∧
    ξ θ p-affineMean θ p ∈ Icc (-0.4:ℝ) 0.025 := by
  obtain ⟨i,a,b,e,t,_⟩ := kernel_active pt nz
  obtain ⟨⟨lo,hi⟩,v⟩ := physical_mean i a
  have h : H θ p = i.alphaMean := by
    rw [H,b,labMean_eq,min_eq_right hi,max_eq_right lo]
  have z : i.Z = Z θ p := by
    change i.X-i.E₀ = _
    change i.X = X θ p at t
    rw [e,t,← decomposition pt]
    ring
  rw [e,z,← h] at v
  exact ⟨⟨i,a,b,h⟩,v⟩

/-- Bounded measurable excess, including at inactive pairs. -/
theorem excess (θ : ℝ) :
    Measurable (ξ θ) ∧ ∀ p, ξ θ p ∈ Icc (60:ℝ) 400 := by
  refine ⟨(H_measurable θ).sub measurable_const,?_⟩
  intro z
  obtain ⟨l,u⟩ := H_range θ z
  unfold ξ
  constructor <;> linarith only [l,u]

end Kernel

end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel
