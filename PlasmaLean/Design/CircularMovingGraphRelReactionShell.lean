/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphRelReactionPressureLaw

/-! # Intrinsic birth-energy shells and fixed momentum range of the local source -/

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

namespace Reaction

open Flight.Species
open scoped ENNReal

open Collision

/-- True laboratory birth energies are intrinsically separated from zero
and have uniform upper bounds at every accepted collision. -/
theorem active_shells {c : ℝ} {y : Draw} (h : y ∈ active c) :
    kineticTest A (alpha y.1 y.2) ∈ Ioo (1700:ℝ) 6100 ∧
    kineticTest N (neutron y.1 y.2) ∈ Ioo (11489:ℝ) 16290 := by
  obtain ⟨i,a,e⟩ := accepted_incident h
  have f : labFrame (i.pD,i.pT) = i.frame := (centered_frame _).symm.trans i.coordinates
  rw [e]
  unfold alpha neutron
  simp only [f]
  exact ⟨i.alpha_window a (mem_sphere_zero_iff_norm.mp y.2.property),
    i.neutron_window a (mem_sphere_zero_iff_norm.mp y.2.property)⟩

/-- Energy windows convert to an actual annulus in physical momentum. -/
theorem momentum_shell {p : Space} {m a b l r : ℝ} (v : m ∈ Ioo a b)
    (w : kineticTest m p ∈ Ioo l r) (s : 0 ≤ a) (t : 0 ≤ l)
    (x : 110000^2 < l * (2*a+l)) (z : r * (2*b+r) < 215000^2) :
    ‖p‖ ∈ Ioo (110000:ℝ) 215000 := by
  have e : kineticTest m p * (2*m + kineticTest m p) = ‖p‖^2 := by
    have j : Collision.H m p ^ 2 = m^2 + ‖p‖^2 := Real.sq_sqrt (by positivity)
    unfold kineticTest
    linarith only [j]
  obtain ⟨i,j⟩ := w
  have k := t.trans i.le
  have d := s.trans v.1.le
  have g := (mul_le_mul i.le (add_le_add (mul_le_mul_of_nonneg_left v.1.le
    (by norm_num : (0:ℝ) ≤ 2)) i.le) (by positivity) k).trans_eq e
  have f := e.symm.trans_le (mul_le_mul j.le (add_le_add (mul_le_mul_of_nonneg_left v.2.le
    (by norm_num : (0:ℝ) ≤ 2)) j.le) (by positivity) (k.trans j.le))
  exact ⟨lt_of_pow_lt_pow_left₀ 2 (norm_nonneg _) (x.trans_le g),
    lt_of_pow_lt_pow_left₀ 2 (by norm_num) (f.trans_lt z)⟩

/-- Both daughter channels lie in a fixed common annulus, uniformly in
the state, giving in particular a lower momentum bound for angular scattering. -/
theorem active_annulus {c : ℝ} {y : Draw} (h : y ∈ active c) :
    ‖alpha y.1 y.2‖ ∈ Ioo (110000:ℝ) 215000 ∧
    ‖neutron y.1 y.2‖ ∈ Ioo (110000:ℝ) 215000 := by
  obtain ⟨d,n⟩ := active_shells h
  exact ⟨momentum_shell Collision.masses.2.2.2.1 d (by norm_num) (by norm_num)
      (by norm_num) (by norm_num),
    momentum_shell Collision.masses.2.2.2.2 n (by norm_num) (by norm_num)
      (by norm_num) (by norm_num)⟩

variable {p : ℝ≥0∞} (P : Parameters) (u : Fiber p)

/-- The two boosted gain densities are supported in their physical energy
windows. This assertion holds on every fiber, without a symmetry hypothesis. -/
theorem birth_shells :
    (∀ᵐ x, kineticTest A x ∉ Ioo (1700:ℝ) 6100 → density P alpha u x = 0) ∧
    (∀ᵐ x, kineticTest N x ∉ Ioo (11489:ℝ) 16290 → density P neutron u x = 0) :=
  ⟨outlet_alpha.support P u ((kinetic_meas A) measurableSet_Ioo)
      (fun _ h => (active_shells h).1),
    outlet_neutron.support P u ((kinetic_meas N) measurableSet_Ioo)
      (fun _ h => (active_shells h).2)⟩

/-- Density-level annular support for both products. -/
theorem birth_annulus :
    ∀ᵐ x, ‖x‖ ∉ Ioo (110000:ℝ) 215000 →
      density P alpha u x = 0 ∧ density P neutron u x = 0 := by
  have b : MeasurableSet {x : Space | ‖x‖ ∈ Ioo (110000:ℝ) 215000} :=
    measurable_norm measurableSet_Ioo
  filter_upwards [outlet_alpha.support P u b (fun _ h => (active_annulus h).1),
    outlet_neutron.support P u b (fun _ h => (active_annulus h).2)] with x a n
  exact fun h => ⟨a h,n h⟩

/-- The explicit range is independent of any prospective outer cutoff. -/
theorem net_radius :
    ∀ᵐ y ∂Flight.Species.μ, 215000 ≤ ‖y.2‖ → net P u y = 0 := by
  apply all_species_ae
  intro i
  filter_upwards [birth_annulus P u,loss_D P u,loss_T P u] with x s d t
  intro h
  obtain ⟨a,n⟩ := s (fun e => h.not_gt e.2)
  have r : x ∉ fuelBox :=
    fun e => h.not_gt ((mem_closedBall_zero_iff.mp e).trans_lt (by norm_num))
  simp [net,place,d,t,a,n,indicator_of_notMem r]

/-- A transfer cutoff on fast kinetic energy acts as the identity on the
entire helium birth source whenever it contains the physical birth window. -/
theorem birth_cut {χ : ℝ → ℝ} (w : ∀ k ∈ Ioo (1700:ℝ) 6100, χ k = 1) :
    (fun x => χ (kineticTest A x) * density P alpha u x) =ᵐ[volume] density P alpha u := by
  filter_upwards [(birth_shells P u).1] with x a
  by_cases d : kineticTest A x ∈ Ioo (1700:ℝ) 6100
  · rw [w _ d,one_mul]
  · rw [a d,mul_zero]

/-- A concrete momentum radius in the shifted source interface. -/
theorem shifted_radius [Fact (1 ≤ p)] (hp : p = 1 ∨ p = 2) (θ : Activation p)
    (ρ t r : ℝ) (h : 215000 ≤ r)
    (b : ∀ᵐ y ∂Flight.Species.μ, y.2 ∉ closedBall (0:Space) r → u y = 0) :
    ∀ᵐ y ∂Flight.Species.μ, y.2 ∉ closedBall (0:Space) r → shifted P hp θ ρ t u y = 0 := by
  filter_upwards [net_radius P u,b,shifted_ae P hp θ ρ t u] with y j k e
  intro a
  have l : 215000 ≤ ‖y.2‖ := h.trans (le_of_not_ge fun q => a (mem_closedBall_zero_iff.mpr q))
  rw [e,j l,k a,mul_zero,mul_zero,add_zero]

end Reaction

end Local

end Kernel

end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel
