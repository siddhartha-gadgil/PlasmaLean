/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphRelResolvedAngularTiltScaledData

/-! # Uniformly subluminal velocity and transverse electric factors -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Pulse

open Fields MeasureTheory Set Filter Topology Metric Flight Flight.Species MaxwellGroup
open Average (Spacetime)
open Rel.Transfer Rel.Kernel.Local.Reaction
open PlasmaLean.Circular.Construction.Flow.Persist.Burn
open scoped NNReal ENNReal

namespace Retarded

open MaxwellGroup.Kirchhoff
open Average (V V_smooth)
open scoped RealInnerProductSpace ContDiff

namespace Tilt

variable {m : Fin 6 → ℝ} {a : Symbol}

theorem one_speed_cap {m : ℝ} (pm : 0 < m) (U : ℝ) :
    ∃ r ∈ Ico (0:ℝ) 1, ∀ p : Space, ‖p‖ ≤ U → ‖V m p‖ ≤ r := by
  let g := fun p : Space => ‖V m p‖
  have d : Continuous g := (V_smooth pm).continuous.norm
  obtain ⟨x,_,h⟩ := (isCompact_closedBall (0:Space) |U|).exists_isMaxOn
    ⟨0,mem_closedBall_self (abs_nonneg U)⟩ d.continuousOn
  refine ⟨g x,⟨norm_nonneg _,sublight pm x⟩,?_⟩
  intro p hp
  exact h (mem_closedBall_zero_iff.mpr (hp.trans (le_abs_self U)))

theorem speed_cap (pm : ∀ i, 0 < m i) (U : ℝ) :
    ∃ r ∈ Ico (0:ℝ) 1, ∀ i (p : Space), ‖p‖ ≤ U → ‖V (m i) p‖ ≤ r := by
  choose r h b using fun i => one_speed_cap (pm i) U
  obtain ⟨i,_,e⟩ := Finset.exists_max_image Finset.univ r Finset.univ_nonempty
  exact ⟨r i,h i,fun j p hp => (b j p hp).trans (e j (Finset.mem_univ j))⟩

theorem speed_cosine {m : ℝ} (pm : 0 < m) {p : Space} (np : p ≠ 0) (w : Space) :
    1 - ‖V m p‖ * (-⟪p,w⟫/‖p‖) = 1 + ⟪V m p,w⟫ := by
  have a : 0 < Collision.H m p := by unfold Collision.H; positivity
  have e := norm_pos_iff.mpr np
  rw [V,norm_smul,Real.norm_of_nonneg (inv_pos.mpr a).le,real_inner_smul_left]
  field_simp
  ring

def electricRow (q : ℝ) (e w : Space) := q • (e - ⟪e,w⟫ • w)

theorem electric_transverse (pm : ∀ i, 0 < m i) (q : Fin 6 → ℝ) (e : Space) (i : Fin 6) :
    Transverse (m i) (electricRow (q i) e) (normal m (electric m q e) i) := by
  refine ⟨?_,?_,?_⟩
  · unfold electricRow
    exact (contDiff_const (c:=q i)).smul ((contDiff_const (c:=e)).sub
      (((contDiff_const (c:=e)).inner ℝ contDiff_id).smul contDiff_id))
  · intro w
    rw [electricRow,real_inner_smul_right,inner_sub_right,real_inner_smul_right,
      real_inner_self_eq_norm_sq,ray_norm,real_inner_comm]
    ring
  intro w
  refine ⟨q i * ⟪e,(w:Space)⟫,?_⟩
  intro p np
  have d := doppler (pm i) w p
  rw [direction_ray] at d
  rw [speed_cosine (pm i) np,normal,electric,electricRow,direction_ray,
    real_inner_smul_left,inner_add_left,real_inner_smul_left,
    real_inner_self_eq_norm_sq,ray_norm,real_inner_smul_right,inner_sub_right,
    real_inner_smul_right]
  field_simp
  ring

def magneticRow (q : ℝ) (e w : Space) := q • cross w e

private theorem cyclic (e v w : Space) : ⟪cross e v,w⟫ = ⟪v,cross w e⟫ := by
  obtain ⟨a,b,c⟩ := cross_coords e v
  obtain ⟨d,f,g⟩ := cross_coords w e
  simp only [EuclideanSpace.inner_eq_star_dotProduct,dotProduct,Fin.sum_univ_three,
    a,b,c,d,f,g,star_trivial]
  ring

theorem magnetic_transverse (pm : ∀ i, 0 < m i) (q : Fin 6 → ℝ) (e : Space) (i : Fin 6) :
    Transverse (m i) (magneticRow (q i) e) (normal m (magnetic m q e) i) := by
  refine ⟨?_,?_,?_⟩
  · exact (contDiff_const (c:=q i)).smul
      (crossBilinear.contDiff.clm_apply (contDiff_const (c:=e)))
  · intro w
    rw [magneticRow,real_inner_smul_right,inner_cross_left_self,mul_zero]
  intro w
  refine ⟨0,?_⟩
  intro p np
  rw [speed_cosine (pm i) np,normal,magnetic,magneticRow,direction_ray,
    real_inner_smul_left,real_inner_smul_right,cyclic,zero_add,div_eq_mul_inv]

end Tilt
end Retarded
end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Pulse
