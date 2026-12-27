/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphRelStationaryEnergy

/-! # The accepted channel in laboratory momentum coordinates -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel

open MeasureTheory Set PlasmaLean.Contract
open scoped NNReal

open Fields Real
open scoped RealInnerProductSpace

namespace Kernel

open Filter Topology Metric
open scoped ContDiff

namespace Local

variable {c θ : ℝ}

/-- Incident cutoff energy for a physical momentum in keV/c. -/
def quadratic (m : ℝ) (p : Space) := ‖p‖^2 / (2*m)

/-- The laboratory kernel in 10⁻²² m³/s with the two incident windows,
threshold gate, fitted cross section and relativistic flux. -/
def accepted (c : ℝ) (p : Space × Space) :=
  window (quadratic Collision.D p.1) * window (quadratic Collision.T p.2) * nuclear c p

/-- The standardized draw has the intended physical cutoff energy. -/
theorem quadratic_scaled {m : ℝ} (hm : 0 < m) (ht : 0 < θ) (z : Space) :
    quadratic (restEnergy m) (fuelMomentum m θ z) = energyAt θ z := by
  rw [← scaled_energy hm ht,quadratic,fuelMomentum,norm_smul,Real.norm_eq_abs,
    mul_pow,sq_abs,Collision.x]
  have pm : 0 < restEnergy m := by unfold restEnergy; positivity
  field_simp

/-- The weighted homogeneous launch uses this very same laboratory channel. -/
theorem accepted_momenta (c : ℝ) (ht : 0 < θ) (y : Space × Space) :
    accepted c (momenta θ y) = kernel c θ y := by
  change window (quadratic (restEnergy Bosch.D) (fuelMomentum Bosch.D θ y.1)) *
    window (quadratic (restEnergy Bosch.Tm) (fuelMomentum Bosch.Tm θ y.2)) * _ = _
  rw [quadratic_scaled (by norm_num [Bosch.D]) ht,
    quadratic_scaled (by norm_num [Bosch.Tm]) ht]
  rfl

/-- Inverse scaling of one physical incoming momentum, valid on all of space. -/
def drawOf (m θ : ℝ) (p : Space) :=
  √(m/θ) • ((299792458:ℝ) • ((restEnergy m)⁻¹ • p))

/-- Every physical momentum is the image of its inverse draw. -/
theorem scale_draw {m : ℝ} (hm : 0 < m) (ht : 0 < θ) (p : Space) :
    fuelMomentum m θ (drawOf m θ p) = p := by
  have pm : 0 < restEnergy m := by unfold restEnergy; positivity
  rw [fuelMomentum,drawOf,scaled,inv_smul_smul₀ (by positivity),
    inv_smul_smul₀ (by norm_num),smul_inv_smul₀ pm.ne']

/-- An inverse on both coordinates. This does not assume a Gaussian input. -/
theorem momenta_onto (ht : 0 < θ) : Function.Surjective (momenta θ) := by
  intro p
  exact ⟨(drawOf Bosch.D θ p.1,drawOf Bosch.Tm θ p.2),
    Prod.ext (scale_draw (by norm_num [Bosch.D]) ht _)
      (scale_draw (by norm_num [Bosch.Tm]) ht _)⟩

/-- Global pointwise bound independent of any chosen momentum cap. -/
theorem accepted_range (hc : c ∈ Icc (52000:ℝ) 52002) (p : Space × Space) :
    accepted c p ∈ Icc (0:ℝ) 16.9 := by
  obtain ⟨y,rfl⟩ := momenta_onto (by norm_num : (0:ℝ) < 15) p
  rw [accepted_momenta c (by norm_num)]
  exact kernel_bound hc (by norm_num) peak y

/-- The two incident windows preserve global smoothness. -/
theorem accepted_smooth (c : ℝ) : ContDiff ℝ ∞ (accepted c) := by
  have s (m : ℝ) : ContDiff ℝ ∞ (quadratic m) :=
    (contDiff_id.norm_sq ℝ).div_const _
  exact (((window_smooth.comp (s Collision.D)).comp contDiff_fst).mul
    ((window_smooth.comp (s Collision.T)).comp contDiff_snd)).mul (nuclear_smooth c)

/-- Every active physical pair is an accepted relativistic incident pair. -/
theorem accepted_incident {p : Space × Space} (nz : accepted c p ≠ 0) :
    ∃ i : Collision.Incident, i.Accepted ∧ p = (i.pD,i.pT) := by
  obtain ⟨y,rfl⟩ := momenta_onto (by norm_num : (0:ℝ) < 15) p
  rw [accepted_momenta c (by norm_num)] at nz
  obtain ⟨i,h,e,_⟩ := kernel_active (by norm_num) nz
  exact ⟨i,h,e⟩

/-- An individual incident cutoff controls physical momentum in keV/c. -/
theorem incoming_cap {m : ℝ} (hm : m ∈ Ioo (0:ℝ) 4700000) {p : Space}
    (b : window (quadratic m p) ≠ 0) : ‖p‖ < 62000 := by
  have h : quadratic m p < 200 := lt_of_not_ge (fun q => b (window_off _ q))
  have a := (div_lt_iff₀ (by linarith only [hm.1] : 0 < 2*m)).mp h
  nlinarith only [a,hm.2]

/-- Active pairs lie inside a common fixed compact momentum cap. -/
theorem accepted_cap {p : Space × Space} (nz : accepted c p ≠ 0) :
    ‖p‖ < 62000 := by
  have h := Collision.masses.2.2.1.2
  unfold Collision.M at h
  have d : Collision.D ∈ Ioo (0:ℝ) 4700000 :=
    ⟨Collision.positive.1,by linarith only [h,Collision.positive.2.1]⟩
  have tr : Collision.T ∈ Ioo (0:ℝ) 4700000 :=
    ⟨Collision.positive.2.1,by linarith only [h,Collision.positive.1]⟩
  rw [Prod.norm_def]
  exact max_lt (incoming_cap d (fun e => nz (by simp [accepted,e])))
    (incoming_cap tr (fun e => nz (by simp [accepted,e])))

/-- The full accepted kernel has compact support without any truncation of
the evolving fuel populations. -/
theorem accepted_compact (c : ℝ) : HasCompactSupport (accepted c) := by
  apply HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall 0 62000)
  exact fun _ h => mem_closedBall_zero_iff.mpr (accepted_cap h).le

end Local

end Kernel

end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel
