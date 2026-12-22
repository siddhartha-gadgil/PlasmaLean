/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularWallTwin

/-! # The fixed-gap estimate for the half derivative -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow
open Set Filter Topology Fields MeasureTheory Real
open scoped Interval
open PolynomialField Vacuum Design.RationalStellarator Real Rotation
open Harmonic Axis Control Forms Contract CircleEquation
open PlasmaLean.Circular.CoilControl.Newton

namespace Persist
open Metric

namespace ClockFace

theorem Twin.half {i : ClockFace} {T : FaceTest} {C B E D s h r a : ℝ} {b : Loss}
    (p : i.Twin T C B E D s h r a b) (pe : 0 ≤ E) {J : ℝ} (pj : 0 < J)
    (x : ModeTests (fun k : FaceMode => k.1 * i.modes T k) (J*(E+D)))
    (y : ModeTests (fun k : FaceMode => k.2 * i.modes T k) (J*(E+D))) :
    halfCost (i.modes T) ≤ D + 2*J*(E+D) := by
  have d := p.mass
  have pd : 0 ≤ D := d.tsum_eq ▸ tsum_nonneg (fun k => sq_nonneg ‖i.modes T k‖)
  have pb : 0 ≤ J*(E+D) := by positivity
  have all (U : Finset FaceMode) :
      ∑ k ∈ U, halfWeight k * ‖i.modes T k‖^2 ≤ D + 2*J*(E+D) := by
    have v := d.summable.sum_le_tsum U (fun k _ => sq_nonneg _) |>.trans_eq d.tsum_eq
    linarith [half_control pb x y U]
  have nn (k : FaceMode) : 0 ≤ halfWeight k * ‖i.modes T k‖^2 :=
    mul_nonneg (zero_le_one.trans (halfWeight_one k)) (sq_nonneg _)
  exact le_of_tendsto (summable_of_sum_le nn all).hasSum (Eventually.of_forall all)

theorem low_mono {i : ClockFace} {T : FaceTest} {A B : ℝ} {S : Finset FaceMode}
    (low : i.Low T A S) (le : A ≤ B) : i.Low T B S :=
  ⟨low.1.trans le, fun k hk => (low.2 k hk).trans le⟩

theorem exclude_unit (i : ClockFace) {C ε : ℝ} (pc : 0 < C) (pe : 0 < ε) :
    ∃ (S : Finset FaceMode) (η : ℝ), 0 < η ∧ ∀ (T : FaceTest) (r : ℝ), 0 < r →
      i.Tests T C ε⁻¹ 1 0 r → i.Low T (η*ε⁻¹) S → False := by
  obtain ⟨B,pb,spec⟩ := i.spectral pc
  obtain ⟨S,η,pη,thin⟩ := thin_modes i.irr pb (half_pos pe)
  refine ⟨S,η,pη,?_⟩
  intro T r pr tests low
  have en : 0 ≤ ε⁻¹ := by positivity
  have modes := spec T ε⁻¹ 1 0 r _ S en zero_le_one le_rfl pr tests low
  rw [zero_div,add_zero] at modes
  obtain ⟨a,b,c,d,e⟩ := modes
  have bad := (thin _ _ _ en a b c d e).1
  rw [div_mul_eq_mul_div,mul_inv_cancel₀ pe.ne'] at bad
  norm_num at bad

end ClockFace

end Persist

end PlasmaLean.Circular.Construction.Flow
