/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularCellContact
public import PlasmaLean.Design.CircularFiniteLaunch
public import PlasmaLean.Design.CircularPositiveLaunch

/-! # A uniform first-contact fraction for particle number and energy -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Liouville

open Set MeasureTheory Matrix Lorentz

theorem cell_fraction {β a width V : ℝ} {B n : Vec3 → Vec3}
    {r : Vec3 → ℝ} {U W : Set Vec3}
    (ha : a ≠ 0) (pw : 0 < width) (cr : Continuous r)
    (hk : IsCompact {y | 0 ≤ r y}) (hw : IsOpen W) (sub : {y | 0 ≤ r y} ⊆ W)
    (hb : ContDiffOn ℝ 1 B W)
    (hn : ∀ y, r y ∈ Icc 0 width → ContDiffAt ℝ 1 n y)
    (nz : ∀ y, r y ∈ Icc 0 width → B y ⬝ᵥ B y ≠ 0)
    (grad : ∀ y, r y ∈ Icc 0 width → ∃ R : Vec3 →L[ℝ] ℝ,
      HasFDerivAt r R y ∧ ∀ w, R w = w ⬝ᵥ n y)
    (tan : ∀ y, r y = 0 → B y ⬝ᵥ n y = 0)
    (near : ∀ y, r y ∈ Icc 0 width → ∃ z, r z = 0 ∧ dist y z ≤ r y)
    (pb : 0 < β) (op : IsOpen U) (ne : U.Nonempty)
    (vol : volume.real U ≤ V) (birth : ∀ x ∈ U, 0 ≤ r x)
    (strip : ∀ z : ℝ, 0 < z → 5*z ≤ width → volume.real (r ⁻¹' Icc 0 (5*z)) ≤ V*z)
    : ∃ K : ℝ, 0 < K ∧ ∀ L : ℝ, 0 < L →
    ∃ φ : ℝ → Phase → Phase, (∀ x, φ 0 x = x) ∧
    (∀ x t, 0 ≤ r (position (φ t x)) →
      HasDerivAt (fun u => φ u x) (lorentz (a*L) B (φ t x)) t) ∧
    (∀ t, Function.Bijective (φ t)) ∧
    ∀ H : ℝ, 0 ≤ H → ∀ energy : Bool,
    0 < (ensemble (weight β energy)).real (position ⁻¹' U) ∧
    (ensemble (weight β energy)).real
      (position ⁻¹' U ∩ hits (fun x t => r (position (φ t x))) H) /
      (ensemble (weight β energy)).real (position ⁻¹' U) ≤ K*(1+H)/L := by
  obtain ⟨C,A,D,_,_,_,flow⟩ := cell_contact ha pw cr hk hw sub hb hn nz grad tan near
    op.measurableSet vol birth strip
  have fu : volume U ≠ ⊤ :=
    (measure_mono (show U ⊆ {y | 0 ≤ r y} from fun x h => birth x h)).trans_lt
      hk.measure_lt_top |>.ne
  let S := ∑' i, binMass V β i*((i:ℝ)+1)^2
  let m := fun e => (ensemble (weight β e)).real (position ⁻¹' U)
  let P := fun e => (C+5*C/width)*S/m e
  let Q := fun e => (5*A*C+D)/3*S/m e
  let R := fun e => max (P e) (Q e)
  let K := max 1 (max (R false) (R true))
  have ub (e) : R e ≤ K := by
    cases e
    · exact le_max_of_le_right (le_max_left _ _)
    · exact le_max_of_le_right (le_max_right _ _)
  refine ⟨K,lt_of_lt_of_le zero_lt_one (le_max_left _ _),?_⟩
  intro L pl
  obtain ⟨φ,start,ode,bij,bound⟩ := flow L pl
  refine ⟨φ,start,ode,bij,?_⟩
  intro H ph e
  have pm : 0 < m e :=
    ENNReal.toReal_pos (positive_launch op ne β e) (finite_launch pb e op.measurableSet fu)
  refine ⟨pm,(div_le_div_of_nonneg_right (bound pb ph e) pm.le).trans ?_⟩
  calc
    _ = (P e + Q e * H)/L := by unfold P Q S; ring
    _ ≤ (K + K*H)/L := div_le_div_of_nonneg_right
      (add_le_add ((le_max_left _ _).trans (ub e))
        (mul_le_mul_of_nonneg_right ((le_max_right _ _).trans (ub e)) ph)) pl.le
    _ = _ := by ring

end PlasmaLean.Circular.Liouville
