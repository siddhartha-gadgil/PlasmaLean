/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularBundleResponse

/-! # Uniqueness of meridional and angular coordinates in a winding -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.CoilControl
open Set Filter Topology Fields MeasureTheory Real
open scoped ContDiff Interval

namespace Mount
open Metric
theorem coords_injective (m : Mount) {ρ : ℝ} (h : ρ < m.R) :
    Set.InjOn (fun q : DiskPoint × ℝ => m.path q.1 q.2)
      (closedBall 0 ρ ×ˢ Ico 0 (2*π)) := by
  rintro ⟨p,t⟩ ⟨hp,ht⟩ ⟨q,s⟩ ⟨hq,hs⟩ eq
  change m.path p t = m.path q s at eq
  obtain ⟨hn,ha,hb⟩ := bundle_normal m.hu m.hv m.ort
  have axial (z : DiskPoint) (a : ℝ) :
      inner ℝ (m.path z a - m.y) (cross m.u m.v) = z 1 := by
    simp [path,bundlePath,ringPath,add_sub_right_comm,inner_add_left,real_inner_smul_left,
      ha,hb,hn]
  have e₁ : p 1 = q 1 := by rw [← axial p t,← axial q s,eq]
  have hp' := disk_radius_pos h hp
  have hq' := disk_radius_pos h hq
  unfold path bundlePath at eq
  rw [e₁] at eq
  let y := m.y + q 1 • cross m.u m.v
  have e₀ : p 0 = q 0 := by
    have a := ring_radius m.hu m.hv m.ort hp' y t
    rw [eq, ring_radius m.hu m.hv m.ort hq'] at a
    exact (add_left_cancel a).symm
  have ep : p = q := by ext i; fin_cases i; exact e₀; exact e₁
  subst p
  have ind : LinearIndependent ℝ ![m.u,m.v] := by
    apply Orthonormal.linearIndependent
    apply orthonormal_iff_ite.mpr
    have e := (real_inner_comm m.u m.v).trans m.ort
    intro i j
    fin_cases i <;> fin_cases j <;> simp [m.hu,m.hv,m.ort,e]
  obtain ⟨k,ek⟩ := ring_injective hq' ind eq
  change 0 ≤ t ∧ t < 2*π at ht
  change 0 ≤ s ∧ s < 2*π at hs
  have z : k = 0 := by
    have a : (-1 : ℝ) < k := by
      apply lt_of_mul_lt_mul_left _ two_pi_pos.le
      linarith
    have b : (k : ℝ) < 1 := by
      apply lt_of_mul_lt_mul_left _ two_pi_pos.le
      linarith
    have a' : -1 < k := by exact_mod_cast a
    have b' : k < 1 := by exact_mod_cast b
    omega
  simp [z] at ek
  rw [ek]

end Mount

end PlasmaLean.Circular.CoilControl
