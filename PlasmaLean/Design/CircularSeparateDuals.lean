/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularGraphCover

/-! # Separating equal-strength gradients by transverse directions -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow
open PolynomialField Vacuum Design.RationalStellarator Real Rotation
open Set Harmonic Axis Filter MeasureTheory Control
open scoped Topology

open Fields Forms Contract
open scoped RealInnerProductSpace


variable {A : ℝ × ℝ → ℝ × ℝ →L[ℝ] Space} {F G : ℝ × ℝ → ℝ}
variable {c C D r ε : ℝ} {q : ℝ × ℝ}

variable {R : ℝ} {L : NNReal} {P : ℝ × ℝ →L[ℝ] ℝ}


variable {ι : ℝ} {Q : ℝ × ℝ →L[ℝ] ℝ}

theorem parallel_kernel (ne : P ≠ Q) {v : ℝ × ℝ} (ep : P v = Q v)
    (nt : ¬ Transverse ι ε v) (y : ℝ × ℝ) (ny : y ≠ 0) (tr : Transverse ι ε y) :
    P y ≠ Q y := by
  intro eq
  have vz : v.2 ≠ 0 := by
    intro e
    exact nt (by simp [Transverse,e])
  let a := y.2/v.2
  have le : y ≠ a • v := by
    intro e
    have nz : a ≠ 0 := fun z => ny (by rw [e,z,zero_smul])
    rw [e] at tr
    unfold Transverse at tr
    simp only [Prod.smul_fst,Prod.smul_snd,smul_eq_mul,mul_left_comm ι a,
      ← mul_sub,abs_mul] at tr
    rw [mul_left_comm] at tr
    exact nt (le_of_mul_le_mul_left tr (abs_pos.mpr nz))
  have zero : (y-a • v).2 = 0 := by
    simp [a,div_mul_cancel₀ _ vz]
  have nz : (y-a • v).1 ≠ 0 := by
    intro e
    exact le (sub_eq_zero.mp (Prod.ext e zero))
  have e₁ : P (1,0) = Q (1,0) := by
    apply mul_left_cancel₀ nz
    rw [← smul_eq_mul,← smul_eq_mul,← map_smul,← map_smul,
      show (y-a • v).1 • ((1,0) : ℝ × ℝ) = y-a • v from
        Prod.ext (by simp) (by simpa using zero.symm)]
    rw [map_sub,map_sub,map_smul,map_smul,eq,ep]
  apply ne
  apply ContinuousLinearMap.ext
  intro z
  have decomp : z = (z.1-z.2/v.2*v.1) • ((1,0) : ℝ × ℝ) + (z.2/v.2) • v := by
    ext <;> simp [div_mul_cancel₀ _ vz]
  rw [decomp,map_add,map_add,map_smul,map_smul,map_smul,map_smul,e₁,ep]

theorem transverse_radius (ι : ℝ) (pe : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ v : ℝ × ℝ, ‖v-(ι,1)‖ < δ → ¬ Transverse ι ε v := by
  have op : IsOpen {v : ℝ × ℝ | |v.1-ι*v.2| < ε*|v.2|} :=
    isOpen_lt (continuous_fst.sub (continuous_const.mul continuous_snd)).abs
      (continuous_const.mul continuous_snd.abs)
  obtain ⟨δ,pd,sub⟩ := Metric.isOpen_iff.mp op (ι,1) (by simpa using pe)
  exact ⟨δ,pd,fun v hv => not_le.mpr (sub (Metric.mem_ball.mpr (by rwa [dist_eq_norm])))⟩

theorem separate_duals {T : ℝ × ℝ →L[ℝ] Space} {B X Y : Space} {w δ : ℝ}
    (ne : P ≠ Q) (dualX : ∀ v, ⟪X,T v⟫ = P v) (dualY : ∀ v, ⟪Y,T v⟫ = Q v)
    (tx : X ∈ range T) (ty : Y ∈ range T) (eq : ‖X‖^2 = ‖Y‖^2)
    (seed : T (ι,1) = w • B) (wp : 0 < w) (wb : w ≤ C)
    (lo : ∀ v, c*‖v‖ ≤ ‖T v‖) (cp : 0 < c)
    (small : C*D < c*δ) (dx : ‖X-B‖ ≤ D) (dy : ‖Y-B‖ ≤ D)
    (radius : ∀ v : ℝ × ℝ, ‖v-(ι,1)‖ < δ → ¬ Transverse ι ε v) :
    ∀ v, v ≠ 0 → Transverse ι ε v → P v ≠ Q v := by
  obtain ⟨x,hx⟩ := tx
  obtain ⟨y,hy⟩ := ty
  let v := (w/2) • (x+y)
  have tv : T v = (w/2) • (X+Y) := by rw [show v = (w/2) • (x+y) from rfl,map_smul,map_add,hx,hy]
  have ker : P v = Q v := by
    rw [← dualX,← dualY,tv,real_inner_smul_right,real_inner_smul_right,inner_add_right,
      inner_add_right,real_inner_self_eq_norm_sq,real_inner_self_eq_norm_sq,real_inner_comm Y X,eq,add_comm]
  apply parallel_kernel ne ker
  apply radius
  apply lt_of_mul_lt_mul_left _ cp.le
  apply (lo _).trans_lt
  rw [map_sub,tv,seed,show (w/2) • (X+Y)-w • B = (w/2) • ((X-B)+(Y-B)) by module]
  rw [norm_smul,Real.norm_of_nonneg (by positivity)]
  have a : ‖(X-B)+(Y-B)‖ ≤ 2*D := by linarith [norm_add_le (X-B) (Y-B)]
  have dp := (norm_nonneg _).trans dx
  linarith [mul_le_mul_of_nonneg_left a wp.le,mul_le_mul_of_nonneg_right wb dp]

end PlasmaLean.Circular.Construction.Flow
