/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Theory.Circular.Control
public import PlasmaLean.Theory.Circular.Rotation

/-!
# Local control from the actual rotating fundamental matrix
Normalize the launch coordinates at an interior time s. For any nonzero
quadrupole, in every open neighbourhood of s there is a second frame
which supplies both the missing trace direction and the quartic average.
-/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Control
open Real Set Filter Rotation
open scoped Topology

/-- Transport in the flux-normalized variables from angle s to angle t,
using the inverse of the unit determinant fundamental matrix at s. -/
def transfer (n a w s t : ℝ) : Frame :=
  let x := Y n a w 0 1 s
  let y := -Y n a w 1 0 s
  let z := -X n a w 0 1 s
  let u := X n a w 1 0 s
  ⟨X n a w x y t, X n a w z u t, Y n a w x y t, Y n a w z u t⟩

variable {n a w : ℝ}

/-- The normalized frame at the launch angle is the identity. -/
theorem transfer_self (hw : w ≠ 0) (freq : w^2 = n^2-a^2) (s : ℝ) :
    transfer n a w s s = Frame.unit := by
  have linX (x y : ℝ) : X n a w x y s =
      x * X n a w 1 0 s + y * X n a w 0 1 s := by unfold X u v; ring
  have linY (x y : ℝ) : Y n a w x y s =
      x * Y n a w 1 0 s + y * Y n a w 0 1 s := by unfold Y u v; ring
  have h := determinant hw freq s
  dsimp [transfer, Frame.unit]
  congr 1
  · rw [linX]; linarith
  · rw [linX]; ring
  · rw [linY]; ring
  · rw [linY]; linarith

/-- The two anisotropy coordinates have slopes given by the rotating
traceless strain. -/
theorem strain (hw : w ≠ 0) (freq : w^2 = n^2-a^2) (s : ℝ) :
    HasDerivAt (fun t => (transfer n a w s t).r) (-4*a*sin (2*(n*s))) s ∧
    HasDerivAt (fun t => (transfer n a w s t).i) (4*a*cos (2*(n*s))) s := by
  have h := transfer_self hw freq s
  have e1 := congrArg Frame.a h
  have e2 := congrArg Frame.b h
  have e3 := congrArg Frame.c h
  have e4 := congrArg Frame.d h
  simp only [transfer, Frame.unit] at e1 e2 e3 e4
  obtain ⟨da,dc⟩ := fundamental hw freq (Y n a w 0 1 s) (-Y n a w 1 0 s) s
  obtain ⟨db,dd⟩ := fundamental hw freq (-X n a w 0 1 s) (X n a w 1 0 s) s
  constructor
  · simp only [Frame.r, transfer, sq]
    convert (((da.mul da).add (db.mul db)).sub (dc.mul dc)).sub (dd.mul dd) using 1
    simp only [ e1,e2,e3,e4, sin_two_mul]
    ring
  · simp only [Frame.i, transfer]
    convert ((da.mul dc).add (db.mul dd)).const_mul 2 using 1
    simp only [ e1,e2,e3,e4, cos_two_mul']
    ring

/-- Every neighbourhood of the launch angle contains a usable second pulse.
Nonzero strain prevents both coordinates from vanishing on a neighbourhood. -/
theorem nearby (hw : w ≠ 0) (freq : w^2 = n^2-a^2) (ha : a ≠ 0) (s : ℝ) :
    ∃ᶠ t in 𝓝 s, 0 < (transfer n a w s t).r^2 + (transfer n a w s t).i^2 := by
  intro h
  have hz : ∀ᶠ t in 𝓝 s, (transfer n a w s t).r = 0 ∧ (transfer n a w s t).i = 0 := by
    filter_upwards [h] with t ht
    push Not at ht
    exact ⟨by nlinarith [sq_nonneg (transfer n a w s t).i],
      by nlinarith [sq_nonneg (transfer n a w s t).r]⟩
  have dr := (strain hw freq s).1.unique
    ((hasDerivAt_const s (0:ℝ)).congr_of_eventuallyEq (hz.mono fun _ e => e.1))
  have di := (strain hw freq s).2.unique
    ((hasDerivAt_const s (0:ℝ)).congr_of_eventuallyEq (hz.mono fun _ e => e.2))
  have sr := (mul_eq_zero.mp dr).resolve_left (mul_ne_zero (by norm_num) ha)
  have ci := (mul_eq_zero.mp di).resolve_left (mul_ne_zero (by norm_num) ha)
  have hsc := sin_sq_add_cos_sq (2*(n*s))
  rw [sr,ci] at hsc
  norm_num at hsc

/-- Multiplying a frame by a scalar restores physical transverse lengths. -/
def scaled (c : ℝ) (M : Frame) : Frame := ⟨c*M.a,c*M.b,c*M.c,c*M.d⟩

/-- Changing the scalar flux normalization preserves anisotropy. -/
theorem scaled_nc (M : Frame) {c : ℝ} (hc : c ≠ 0) (hm : 0 < M.r^2+M.i^2) :
    0 < (scaled c M).r^2 + (scaled c M).i^2 := by
  have e : (scaled c M).r^2 + (scaled c M).i^2 = c^4 * (M.r^2+M.i^2) := by
    simp only [scaled,Frame.r,Frame.i]
    ring
  rw [e]
  positivity

/-- Physical transport for b(t) = 2 - cos(t). -/
def physical (n a w s t : ℝ) : Frame :=
  scaled (√(2 - cos s) / √(2 - cos t)) (transfer n a w s t)

/-- Strict positivity of the normalization on the full circle. -/
theorem strength (s : ℝ) : 0 < √(2 - cos s) :=
  sqrt_pos.mpr (by linarith [cos_le_one s])

/-- The physical frame agrees with launch coordinates at s. -/
theorem physical_self (hw : w ≠ 0) (freq : w^2 = n^2-a^2) (s : ℝ) :
    physical n a w s s = Frame.unit := by
  simp [physical,transfer_self hw freq, div_self (strength s).ne',scaled,Frame.unit]


end PlasmaLean.Circular.Control
