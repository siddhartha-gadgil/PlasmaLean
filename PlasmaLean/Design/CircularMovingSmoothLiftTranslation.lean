/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingSmoothLiftProduct

/-! # Endpoint energy of the translated ambient displacement -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist
open Set Fields Filter Topology MeasureTheory Real Metric
open CoilControl CoilControl.Newton
open scoped ContDiff fwdDiff


open Frequency CurvedFace


/-- Dyadic differences of an ambient field pulled back as a function. -/
def shiftedMotion (P : AmbientShift) (U : Space → Space) (s j : ℕ) (y : Space) : Space :=
  Δ_[dyStep j] ^[s] (fun t => U (P.move t y)) 0

theorem shiftedMotion_smooth (P : AmbientShift) {U : Space → Space}
    (cu : ContDiff ℝ 1 U) (s j : ℕ) : ContDiff ℝ 1 (shiftedMotion P U s j) := by
  suffices ∀ z, ContDiff ℝ 1 (fun y => Δ_[dyStep j] ^[s] (fun t => U (P.move t y)) z)
    from this 0
  induction s with
  | zero =>
    intro z
    exact cu.comp ((P.regular z).of_le (by simp))
  | succ s ih =>
    intro z
    simp only [Function.iterate_succ_apply',fwdDiff]
    exact (ih (z+dyStep j)).sub (ih z)

theorem shiftedMotion_outside (i : CurvedFace) {P : AmbientShift} {d : ℝ} {e : Plane}
    (sh : ∀ t r, |r| ≤ d → ∀ q, P.move t (i.tube (r,q)) = i.tube (r,q+t • e))
    {U : Space → Space} (zero : ∀ y, y ∉ i.tube '' cellBand (d/2) → U y = 0)
    (s j : ℕ) (y : Space) (hy : y ∉ i.tube '' cellBand (d/2)) :
    shiftedMotion P U s j y = 0 := by
  have eq (t : ℝ) : U (P.move t y) = 0 := by
    apply zero
    rintro ⟨⟨r,q⟩,hr,he⟩
    obtain ⟨p,hp,hq⟩ := i.tube_cell r (q+(-t) • e)
    have ar : |r| ≤ d/2 := abs_le.mpr hr.1
    have hd : |r| ≤ d := by linarith [abs_nonneg r]
    apply hy
    refine ⟨(r,p),⟨hr.1,hp⟩,?_⟩
    rw [hq,← sh (-t) r hd q,he,P.inverse]
  suffices ∀ z, Δ_[dyStep j] ^[s] (fun t => U (P.move t y)) z = 0 from this 0
  induction s with
  | zero => exact eq
  | succ s ih => simp only [Function.iterate_succ_apply',fwdDiff,ih,sub_zero,forall_const]

/-- The endpoint square function of the full ambient field, with both
the Fourier displacement and the meridional weight translated. -/
theorem CurvedFace.translated_motion (i : CurvedFace) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ d : ℝ, 0 < d → d < δ →
    ∀ {β : ℝ → ℝ}, ContDiff ℝ ∞ β → HasCompactSupport β →
    ∀ {n : ℕ}, 5 ≤ n+1 → ∀ x : ScalarModes, ∀ e : Plane, (∀ k, |angularRate k e| ≤ R k 0) →
    ∀ m : Plane → Space, ContDiff ℝ ∞ m →
    ∀ U : Space → Space, ContDiff ℝ 1 U →
    (∀ y, y ∉ i.tube '' cellBand (d/2) → U y = 0) →
    (∀ r, |r| ≤ d → ∀ q, U (i.tube (r,q)) = (damped (n+1) β x r q).re • m q) →
    ∀ P : AmbientShift, (∀ t r, |r| ≤ d → ∀ q, P.move t (i.tube (r,q)) = i.tube (r,q+t • e)) →
    Summable (fun j : ℕ => ((2:ℝ)^j)^(2*n+1) * motionEnergy (shiftedMotion P U (n+1) j)) := by
  obtain ⟨δ,C,pδ,pC,transfer⟩ := i.motion_transfer
  refine ⟨δ,pδ,?_⟩
  intro d pd hd β cb kb n hs x e he m cm U cu zero eq P sh
  have B := translated_box_square hs cb kb x he cm (d/2)
  refine (B.square.mul_left C).of_nonneg_of_le (fun j => mul_nonneg (by positivity)
    (integral_nonneg fun _ => by positivity)) ?_
  intro j
  rw [mul_left_comm C]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply transfer d pd hd _ (shiftedMotion_smooth P cu _ j)
    (shiftedMotion_outside i sh zero _ j) _ (B.regular j)
  intro r hr q
  simp only [shiftedMotion,sh _ _ hr,eq _ hr]

end PlasmaLean.Circular.Construction.Flow.Persist
