/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularUniformScale
public import PlasmaLean.Design.CircularHeightWindow
public import PlasmaLean.Design.CircularWindow
public import PlasmaLean.Design.CircularFullBand

/-! # Elementary spatial, energy and pitch windows -/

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

/-- Central pitch at field amplitude one. -/
def centralPitch (θ : ℝ) := (2-cos θ)⁻¹

/-- The unscaled pitch window. -/
def pitchWindow (θ d : ℝ) := Icc (centralPitch θ - d) (centralPitch θ + d)

/-- Reference population using the spatial ball without any velocity selection. -/
def referenceSet (p : Poly) (θ R m e₀ e₁ d : ℝ) :=
  trappedReference (target p) m (spatialSupport θ R) (Icc e₀ e₁) (pitchWindow θ d)

theorem centralPitch_pos (θ : ℝ) : 0 < centralPitch θ :=
  inv_pos.mpr (by linarith [cos_le_one θ])

theorem support_near (θ μ : ℝ) {R : ℝ} (hr : 0 < R) :
    spatialSupport θ R ∈ 𝓝 (mirrorCenter θ μ) :=
  (continuous_fst.tendsto (mirrorCenter θ μ)) (Metric.closedBall_mem_nhds _ hr)

include D in
/-- A birth specified only by its position, energy and pitch is eligible.
The launch point may have either sign of parallel velocity. -/
theorem window_near (hh : IsHarmonic p) (hp : Seed.Fits p)
    {U : Set (Euclid3 × ℝ)} (hu : U ∈ 𝓝 (circle θ,(0:ℝ))) :
    ∃ R d : ℝ, 0 < R ∧ 0 < d ∧ d < centralPitch θ ∧
      (∀ x ∈ Metric.closedBall (circle θ) R, ContinuousAt (target p) x) ∧
      ∀ R' d' m e₀ e₁ : ℝ, R' ≤ R → 0 < d' → d' ≤ d → 0 < m → 0 < e₀ →
        let W := window p θ R' m e₀ e₁ (centralPitch θ-d') (centralPitch θ+d')
        referenceSet p θ R' m e₀ e₁ d' = W ∧
        ∀ b ∈ W, normalized m b ∈ U ∧ 0 < b.2.2 ∧ b.2.2 ≤ (2*centralPitch θ)*e₁ := by
  have good := (D.state_valid hh hp π).self_of_nhds
  rw [D.center_state] at good
  have vac : VacuumField domain (target p) := PolynomialField.toroidal_vacuum 2 p hh
  obtain ⟨s,hs,sub⟩ := Metric.nhds_basis_closedBall.mem_iff.mp (vac.isOpen.mem_nhds good.1)
  obtain ⟨R,d,rp,dp,small,loc⟩ :=
    D.height_window hh hp (inter_mem hu (D.mirror_states hh hp))
  refine ⟨min R s,d,lt_min rp hs,dp,small,?_,?_⟩
  · exact fun x hx => (vac.contDiffOn.contDiffAt (vac.isOpen.mem_nhds
      (sub (Metric.closedBall_subset_closedBall (min_le_right R s) hx)))).continuousAt
  intro R' d' m e₀ e₁ rad dl du hm he W
  have pos := sub_pos.mpr (du.trans_lt small)
  have result (b : GCBirth) (hb : b ∈ W) :
      normalized m b ∈ U ∧ 0 < b.2.2 ∧ b.2.2 ≤ (2*centralPitch θ)*e₁ ∧
      RegularMirrorBirth (target p) b.1 (birthEnergy p m b / b.2.2) := by
    obtain ⟨hs',en,pi⟩ := hb
    have ep := he.trans_le en.1
    have mu := (mul_pos pos ep).trans_le ((le_div_iff₀ ep).mp pi.1)
    have bd : b.2.2 ≤ (2*centralPitch θ)*e₁ := by
      apply ((div_le_iff₀ ep).mp pi.2).trans
      exact mul_le_mul (by unfold centralPitch at *; linarith) en.2 ep.le
        (mul_nonneg (by norm_num) (centralPitch_pos θ).le)
    have a : 0 < hamiltonian p (normalized m b) := by
      rw [← height_normalized hm mu]
      exact div_pos ep mu
    have r : dist (normalized m b).1 (circle θ) ≤ R :=
      (Metric.mem_closedBall.mp hs').trans (rad.trans (min_le_left _ _))
    have i : |(hamiltonian p (normalized m b))⁻¹ - (2-cos θ)⁻¹| ≤ d := by
      rw [← height_normalized hm mu,inv_div,abs_le]
      change -(d:ℝ) ≤ b.2.2 / birthEnergy p m b - centralPitch θ ∧
        b.2.2 / birthEnergy p m b - centralPitch θ ≤ d
      constructor <;> linarith [pi.1,pi.2]
    obtain ⟨mem,mir⟩ := loc _ r a i
    rw [height_normalized hm mu]
    exact ⟨mem,mu,bd,mir⟩
  refine ⟨Set.Subset.antisymm ?_ ?_,fun b hb => ?_⟩
  · exact fun b h => ⟨h.1,h.2.2.2.1,h.2.2.2.2.1⟩
  · intro b hb
    obtain ⟨_,mu,_,mir⟩ := result b hb
    exact ⟨hb.1,mu,he.trans_le hb.2.1.1,hb.2.1,hb.2.2,mir⟩
  obtain ⟨mem,mu,bd,_⟩ := result b hb
  exact ⟨mem,mu,bd⟩

end PlasmaLean.Circular.Construction.Flow.PhaseData
