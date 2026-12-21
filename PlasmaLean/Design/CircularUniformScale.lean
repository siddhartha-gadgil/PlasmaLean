/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularBandContract

/-! # Uniform control for a whole window of energies -/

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

/-- Vary moment all the way down to zero without changing the normalized
launch neighborhood. The time estimate uses only an upper speed cap. -/
theorem uniform_scale (hh : IsHarmonic p) (hp : Seed.Fits p) (h : D.TimeHorizon)
    {m r K : ℝ} (hm : 0 < m) (hr : 0 < r) (hk : 0 < K) :
    ∃ C η : ℝ, 0 < C ∧ 0 < η ∧ ∃ U ∈ 𝓝 (circle θ,(0:ℝ)),
      ∀ ε : ℝ, ε ≠ 0 → |ε| < η → ∀ b : GCBirth, 0 < b.2.2 →
        speedScale m b < K → normalized m b ∈ U →
        TubeOrbit p m ε⁻¹ r (C/ε^2) b := by
  obtain ⟨C,cp,near⟩ := D.center_survives hh hp h hr
  obtain ⟨I,hi,U,hu,sub⟩ := mem_nhds_prod_iff.mp near
  obtain ⟨η,pos,ball⟩ := Metric.mem_nhds_iff.mp hi
  refine ⟨C/(K^3*m^2),η/(m*K),by positivity,by positivity,U,hu,?_⟩
  intro ε ne small b hb ub label
  have sc : 0 < speedScale m b := Real.sqrt_pos.mpr (div_pos hb hm)
  have n : m*speedScale m b*ε ≠ 0 := by positivity
  have sm : |m*speedScale m b*ε| < η := by
    rw [abs_mul,abs_of_pos (mul_pos hm sc)]
    apply (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ub.le hm.le)
      (abs_nonneg ε)).trans_lt
    rw [mul_comm]
    exact (lt_div_iff₀ (by positivity)).mp small
  have q : Survives p r C (m*speedScale m b*ε) (normalized m b) :=
    sub (show (m*speedScale m b*ε,normalized m b) ∈ I ×ˢ U from
      ⟨ball (by simpa using sm),label⟩) n
  have s := scale_orbit_bound hm sc ub cp (q.orbit hh n)
  rw [← scale_eq hm hb] at s
  exact s

/-- Fixed charge and arbitrary prescribed duration. The base-field
trajectory with charge Lq is also the scaled-field trajectory with charge q
when its moment is divided by L. -/
theorem uniform_duration (hh : IsHarmonic p) (hp : Seed.Fits p) (h : D.TimeHorizon)
    {m r K : ℝ} (hm : 0 < m) (hr : 0 < r) (hk : 0 < K) :
    ∃ U ∈ 𝓝 (circle θ,(0:ℝ)), ∀ q : ℝ, q ≠ 0 → ∀ t : ℝ, 0 < t →
      ∀ᶠ L : ℝ in atTop, ∀ b : GCBirth, 0 < b.2.2 →
        speedScale m b < K → normalized m b ∈ U →
        TubeOrbit p m (L*q) r t b := by
  obtain ⟨C,η,hC,hη,U,hu,all⟩ := D.uniform_scale hh hp h hm hr hk
  refine ⟨U,hu,?_⟩
  intro q hq t ht
  have lim : Tendsto (fun L : ℝ => (L*q)⁻¹) atTop (𝓝 0) := by
    simp_rw [mul_inv_rev]
    simpa using (tendsto_const_nhds (x := q⁻¹)).mul
      (tendsto_inv_atTop_zero (𝕜 := ℝ))
  have time := (tendsto_const_nhds (x := t)).mul (lim.pow 2)
  filter_upwards [eventually_gt_atTop (0:ℝ),lim.abs.eventually
    (gt_mem_nhds (by simpa using hη)),time.eventually (gt_mem_nhds (by simpa using hC))]
    with L hl small budget b hb ub label
  have nz := inv_ne_zero (mul_ne_zero hl.ne' hq)
  obtain ⟨γ,orb,reg⟩ := all _ nz small b hb ub label
  rw [inv_inv] at orb
  have le : t ≤ C/((L*q)⁻¹)^2 := (le_div_iff₀ (sq_pos_of_ne_zero nz)).mpr
    (le_of_lt budget)
  exact ⟨γ,⟨orb.1,fun s hs => orb.2 s (Icc_subset_Icc_right le hs)⟩,
    fun s hs => reg s (Icc_subset_Icc_right le hs)⟩

end PlasmaLean.Circular.Construction.Flow.PhaseData
