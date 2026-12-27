/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphRelDaughterBox

/-! # Explicit global inverse of a massive product boost -/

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

open Collision

namespace Inverse

variable {m W : ℝ}

/-- Sum of the positive energies of a single particle in two frames. -/
def energySum (m : ℝ) (w y : Space) := Collision.H m y + Collision.H m w

/-- The denominator in the formula reconstructing total momentum. -/
def divisor (m : ℝ) (w y : Space) := energySum m w y * Collision.H m w + ⟪y-w,w⟫

/-- Total laboratory momentum from a centre momentum w of one product and
its laboratory momentum y. All momenta are in physical units with c = 1. -/
def total (W m : ℝ) (w y : Space) : Space :=
  (W * energySum m w y / divisor m w y) • (y-w)

/-- Strict timelikeness excludes any singular denominator, even off the event window. -/
theorem energySum_pos (p : 0 < m) (w y : Space) : 0 < energySum m w y :=
  add_pos (H_pos p _) (H_pos p _)

/-- The denominator is half the Minkowski square of the energy sum with
momentum difference. -/
theorem twice (m : ℝ) (w y : Space) :
    2 * divisor m w y = energySum m w y ^ 2 - ‖y-w‖^2 := by
  rw [divisor,energySum,inner_sub_left,real_inner_self_eq_norm_sq,norm_sub_sq_real]
  linarith only [H_sq m y,H_sq m w]

/-- Positivity is global, including y = w. -/
theorem divisor_pos (p : 0 < m) (w y : Space) : 0 < divisor m w y := by
  have a : ‖y-w‖ < energySum m w y :=
    (norm_sub_le _ _).trans_lt (add_lt_add (timelike p y) (timelike p w))
  linarith only [twice m w y,
    (sq_lt_sq₀ (norm_nonneg _) (energySum_pos p w y).le).mpr a]

/-- The exact energy sum is the boost coefficient times the two total energies. -/
theorem energySum_boost (f : Frame) (p : 0 < m) (w : Space) :
    energySum m w (f.momentum (Collision.H m w) w) =
      f.coeff (Collision.H m w) w * (f.U+f.W) := by
  rw [energySum,← f.transform_H p w,f.energy_eq]
  linarith only [f.center_eq (Collision.H m w) w]

/-- The formula recovers the total momentum of any physical frame. -/
theorem recover (f : Frame) (p : 0 < m) (w : Space) :
    total f.W m w (f.momentum (Collision.H m w) w) = f.P := by
  let e := Collision.H m w
  let r := f.coeff e w
  let y := f.momentum e w
  have z : y-w = r • f.P := add_sub_cancel_left _ _
  have t : energySum m w y = r * (f.U+f.W) := energySum_boost f p w
  have d : divisor m w y = f.W * energySum m w y * r := by
    change energySum m w y * e + ⟪y-w,w⟫ = _
    rw [z,t,real_inner_smul_left,f.dot]
    have k : e + f.shift w = r*f.W := by linarith only [f.center_eq e w]
    calc
      _ = r * (f.U+f.W) * (e+f.shift w) := by ring
      _ = _ := by rw [k]; ring
  change (f.W * energySum m w y / divisor m w y) • (y-w) = f.P
  rw [z,smul_smul,div_mul_eq_mul_div,← d,div_self (divisor_pos p w y).ne',one_smul]

/-- Reconstructed total energy, with the positive square root. -/
theorem total_energy (u : 0 < W) (p : 0 < m) (w y : Space) :
    Collision.H W (total W m w y) + W =
      W * energySum m w y ^ 2 / divisor m w y := by
  let s := energySum m w y
  let D₀ := divisor m w y
  have e : ‖y-w‖^2 = s^2 - 2*D₀ := by
    dsimp [s,D₀]
    linarith only [twice m w y]
  have d : 0 < D₀ := divisor_pos p w y
  have r : 0 < s^2-D₀ := by linarith only [e,d,sq_nonneg ‖y-w‖]
  have q : Collision.H W (total W m w y) = W * (s^2-D₀) / D₀ := by
    apply (sq_eq_sq₀ (H_pos u _).le (by positivity)).mp
    change Collision.H W ((W*s/D₀) • (y-w)) ^ 2 = _
    rw [H_sq,norm_smul,mul_pow,Real.norm_eq_abs,sq_abs,e]
    field_simp
    ring
  change _ + W = W*s^2/D₀
  rw [q]
  field_simp
  ring

/-- Every laboratory momentum is attained, without an exceptional set
or a branch choice. -/
theorem realize (u : 0 < W) (p : 0 < m) (w y : Space) :
    (Frame.fromCenter (total W m w y) W u).momentum (Collision.H m w) w = y := by
  let f := Frame.fromCenter (total W m w y) W u
  let s := energySum m w y
  let D₀ := divisor m w y
  have d : 0 < D₀ := divisor_pos p w y
  have t : 0 < s := energySum_pos p w y
  have e : f.U+f.W = W*s^2/D₀ := total_energy u p w y
  have a : f.shift w = ⟪y-w,w⟫/s := by
    rw [Frame.shift,e]
    change ⟪(W*s/D₀) • (y-w),w⟫ / (W*s^2/D₀) = _
    rw [real_inner_smul_left]
    field_simp
  have k : f.coeff (Collision.H m w) w * (W*s/D₀) = 1 := by
    rw [Frame.coeff,a]
    change (Collision.H m w + ⟪y-w,w⟫/s)/W * (W*s/D₀) = 1
    field_simp
    change _ = s * Collision.H m w + ⟪y-w,w⟫
    ring
  change w + f.coeff (Collision.H m w) w • ((W*s/D₀) • (y-w)) = y
  rw [smul_smul,k,one_smul,add_sub_cancel]

/-- Smoothness of the inverse, jointly in the two product momenta and
the total mass. -/
theorem smooth_total {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (p : 0 < m) {R : X → ℝ} {w y : X → Space}
    (r : ContDiff ℝ ∞ R) (a : ContDiff ℝ ∞ w) (b : ContDiff ℝ ∞ y) :
    ContDiff ℝ ∞ (fun x => total (R x) m (w x) (y x)) := by
  have e := smooth_H contDiff_const a (fun _ => p)
  have s := (smooth_H contDiff_const b (fun _ => p)).add e
  have d := (s.mul e).add ((b.sub a).inner ℝ a)
  exact ((r.mul s).div d (fun x => (divisor_pos p (w x) (y x)).ne')).smul (b.sub a)

end Inverse

end Local

end Kernel

end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel
