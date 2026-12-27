/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingSmoothLiftWeight

/-! # Dyadic energy of angular differences on a curved face -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist
open Set Fields Filter Topology MeasureTheory Real Metric
open CoilControl CoilControl.Newton
open scoped ContDiff fwdDiff


open Frequency CurvedFace


theorem Frequency.angularDifference_smooth {F : ℝ → Plane → ℂ}
    (cf : ContDiff ℝ 1 (Function.uncurry F)) (e : Plane) (h : ℝ) (s : ℕ) :
    ContDiff ℝ 1 (Function.uncurry (angularDifference F e h s)) := by
  suffices ∀ z : ℝ, ContDiff ℝ 1 (fun p : BoxPoint =>
      Δ_[h] ^[s] (fun t => F p.1 (p.2+t • e)) z) from this 0
  induction s with
  | zero =>
    intro z
    exact cf.comp (contDiff_fst.prodMk (contDiff_snd.add contDiff_const))
  | succ n ih =>
    intro z
    simp only [Function.iterate_succ_apply',fwdDiff]
    exact (ih (z+h)).sub (ih z)

theorem Frequency.damped_smooth {b : ℝ → ℝ} (cb : ContDiff ℝ ∞ b) (kb : HasCompactSupport b)
    {s : ℕ} (hs : 5 ≤ s) (x : ScalarModes) :
    ContDiff ℝ 1 (Function.uncurry (damped s b x)) := by
  have c := damped_joint cb kb (s := s) (m := 1) hs
  exact (show ContDiff ℝ 1 _ by simpa using c).comp
    (contDiff_const.prodMk contDiff_id)

/-- The dyadic half-order cost of weighted displacements lifts to physical
space. The ambient displacements may use any extension with the stated
support and collar equations. -/
theorem CurvedFace.damped_motion_square (i : CurvedFace) :
    ∃ δ C : ℝ, 0 < δ ∧ 0 < C ∧ ∀ d : ℝ, 0 < d → d < δ →
    ∀ {b : ℝ → ℝ}, ContDiff ℝ ∞ b → HasCompactSupport b →
    ∀ {n : ℕ}, 5 ≤ n+1 → ∀ x : ScalarModes, ∀ e : Plane, (∀ k, |angularRate k e| ≤ R k 0) →
    ∀ m : Plane → Space, ContDiff ℝ 1 m →
    ∀ M : ℝ, (∀ q ∈ angularCell, ‖m q‖ ≤ M ∧ ‖fderiv ℝ m q‖ ≤ M) →
    ∀ U : ℕ → Space → Space, (∀ j, ContDiff ℝ 1 (U j)) →
    (∀ j y, y ∉ i.tube '' cellBand (d/2) → U j y = 0) →
    (∀ j r, |r| ≤ d → ∀ q, U j (i.tube (r,q)) =
      (angularDifference (damped (n+1) b x) e ((2:ℝ)^j)⁻¹ (n+1) r q).re • m q) →
    let A := fun j : ℕ => ((2:ℝ)^j)^(2*n+1) * motionEnergy (U j)
    Summable A ∧ (∑' j, A j) ≤ C * M^2 * (profileEnergy b 1 * ((4:ℝ)^(n+1)+4) *
      ∑' k, (R k 0 ^ (n+1) * ‖realCoeff (amplitude (n+1) x) k‖)^2) := by
  obtain ⟨δ,C,pδ,pC,weighted⟩ := i.weighted_motion
  refine ⟨δ,C,pδ,pC,?_⟩
  intro d pd hd b cb kb n hs x e he m cm M hm U cu zero eq A
  let a := realCoeff (amplitude (n+1) x)
  let F := fun j : ℕ => angularDifference (damped (n+1) b x) e ((2:ℝ)^j)⁻¹ (n+1)
  let B := fun j : ℕ => ((2:ℝ)^j)^(2*n+1) * (∫ t, cylinderFirst (F j) t)
  have ha : Summable (fun k => (R k 0 ^ (n+1) * ‖a k‖)^2) := by
    have hz : 4 ≤ n+1 := by omega
    simpa only [loadCoeff_synthesis hz] using loadCoeff_synthesis_summable hz x
  have lower (j) : 0 ≤ A j := mul_nonneg (by positivity)
    (integral_nonneg fun _ => by positivity)
  have bound (j) : A j ≤ C * M^2 * B j := by
    have cf := angularDifference_smooth (damped_smooth cb kb hs x) e ((2:ℝ)^j)⁻¹ (n+1)
    have ig := (damped_difference_bound cb kb a e ((2:ℝ)^j)⁻¹ (n+1) (phase_single ha _ _)).1
    unfold A B
    rw [mul_left_comm]
    exact mul_le_mul_of_nonneg_left (weighted d pd hd _ (cu j) (zero j) _ cm M hm _
      cf ig (eq j)) (by positivity)
  obtain ⟨sm,bm⟩ := damped_square cb kb a e he ha
  have sb : Summable (fun j => C * M^2 * B j) := sm.mul_left _
  have sa := sb.of_nonneg_of_le lower bound
  refine ⟨sa,(sa.tsum_le_tsum bound sb).trans ?_⟩
  rw [tsum_mul_left,mul_assoc (profileEnergy b 1)]
  exact mul_le_mul_of_nonneg_left bm (by positivity)

end PlasmaLean.Circular.Construction.Flow.Persist
