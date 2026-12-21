/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularLocalBirth
public import PlasmaLean.Design.CircularMirrorBirth

/-! # Regular mirror eligibility in a physical birth neighborhood -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.PhaseData
open PolynomialField Vacuum Design.RationalStellarator Real Rotation
open Set Harmonic Axis Filter MeasureTheory Control
open scoped Topology

open Kinetic.GCLittlejohn Kinetic.VacuumLittlejohnLocal Contract Fields
open scoped RealInnerProductSpace
local notation "State" => Euclid3 × ℝ
variable {p : Poly}

variable {g : Flow p π} {θ : ℝ} (D : PhaseData g θ)

include D in
/-- Unit-scale mirror height in the physical position and velocity chart. -/
theorem mirror_states (hh : IsHarmonic p) (hp : Seed.Fits p) :
    ∀ᶠ y in 𝓝 (circle θ,(0:ℝ)), RegularMirrorBirth (target p) y.1 (hamiltonian p y) := by
  rw [← D.center_state]
  apply Filter.Eventually.filter_mono (D.state_open hh hp π)
  rw [Filter.eventually_map]
  have snd : Tendsto Prod.snd (𝓝 (π,2-cos θ,(0:Plane))) (𝓝 (2-cos θ,(0:Plane))) :=
    continuousAt_snd
  filter_upwards [snd.eventually (D.mirror_birth hh hp),D.energy_pullback π] with x birth he
  rw [he]
  exact birth x.1

/-- Physical energy at birth using the contract convention. -/
def birthEnergy (p : Poly) (m : ℝ) (b : GCBirth) :=
  Kinetic.GCLittlejohn.hamiltonian m b.2.2 (target p) b.1 b.2.1

theorem height_normalized {m : ℝ} {b : GCBirth} (hm : 0 < m) (hb : 0 < b.2.2) :
    birthEnergy p m b / b.2.2 = hamiltonian p (normalized m b) := by
  have e := hamiltonian_moment_scale (target p) b.1 m (speedScale m b) (normalized m b).2
  have v : speedScale m b * (normalized m b).2 = b.2.1 :=
    (congrArg (fun y : GCBirth => y.2.1) (scale_eq hm hb)).symm
  have u : m*speedScale m b^2 = b.2.2 :=
    (congrArg (fun y : GCBirth => y.2.2) (scale_eq hm hb)).symm
  rw [v,u] at e
  unfold birthEnergy
  rw [e,mul_div_cancel_left₀ _ hb.ne']
  simp [Kinetic.GCLittlejohn.hamiltonian,hamiltonian,normalized,add_comm]

include D in
theorem center_height :
    hamiltonian p (circle θ,0) = 2-cos θ := by
  rw [← D.center_state]
  exact (D.energy_pullback π).self_of_nhds

include D in
/-- Open conditions on the birth, energy and pitch are inherited by all
nearby states. The turning-point condition follows from the mirror chart. -/
theorem reference_near (hh : IsHarmonic p) (hp : Seed.Fits p)
    {m μ : ℝ} (hm : 0 < m) (hu : 0 < μ)
    {S : Set GCBirth} {E I : Set ℝ}
    (hs : S ∈ 𝓝 (mirrorCenter θ μ)) (he : E ∈ 𝓝 (μ*(2-cos θ)))
    (hi : I ∈ 𝓝 ((2-cos θ)⁻¹)) :
    trappedReference (target p) m S E I ∈ 𝓝 (mirrorCenter θ μ) := by
  let a := 2-cos θ
  have ap : 0 < a := by unfold a; linarith [cos_le_one θ]
  let o := mirrorCenter θ μ
  have cp : Tendsto (fun b : GCBirth => b.2.2) (𝓝 o) (𝓝 μ) := continuousAt_snd.snd
  have pos := cp.eventually (lt_mem_nhds hu)
  have nb := normalized_near (θ := θ) hm hu
  have chart := (D.state_valid hh hp π).self_of_nhds
  rw [D.center_state] at chart
  have ca : ContinuousAt (hamiltonian p) (circle θ,0) :=
    (physical_regular hh chart.1 chart.2).2.continuousAt
  have t : Tendsto (fun b => hamiltonian p (normalized m b)) (𝓝 o) (𝓝 a) := by
    rw [show a = _ from D.center_height.symm]
    exact ca.tendsto.comp nb
  have e : Tendsto (birthEnergy p m) (𝓝 o) (𝓝 (μ*a)) := by
    apply (cp.mul t).congr'
    filter_upwards [pos] with b hb
    exact (mul_comm _ _).trans ((div_eq_iff hb.ne').mp (height_normalized (p := p) hm hb)).symm
  have pit : Tendsto (fun b => b.2.2 / birthEnergy p m b) (𝓝 o) (𝓝 a⁻¹) := by
    rw [show a⁻¹ = μ/(μ*a) by field_simp]
    exact cp.div e (mul_pos hu ap).ne'
  change ∀ᶠ b in 𝓝 o, b ∈ trappedReference (target p) m S E I
  filter_upwards [hs,pos,e.eventually (lt_mem_nhds (mul_pos hu ap)),e.eventually he,
    pit.eventually hi,nb.eventually (D.mirror_states hh hp)] with b s u ep en pitch mir
  refine ⟨s,u,ep,en,pitch,?_⟩
  change RegularMirrorBirth (target p) b.1 (birthEnergy p m b / b.2.2)
  rw [height_normalized hm u]
  exact mir

end PlasmaLean.Circular.Construction.Flow.PhaseData
