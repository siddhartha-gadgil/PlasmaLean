/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularShearMean

/-! # A horizontal translation replaces the mean shear in the scalar equation -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow
open Set Filter Topology Fields MeasureTheory Real
open scoped Interval
open PolynomialField Vacuum Design.RationalStellarator Real Rotation
open Harmonic Axis Control Forms Contract CircleEquation
open PlasmaLean.Circular.CoilControl.Newton

namespace RotationSeries

theorem translation_mean {b A B C : ℝ} {D T w : ℂ → ℂ}
    (pb : 0 < b) (d : Band b A D) (t : Band b B T) (v : Band b C w)
    (lo : ∀ x : ℝ, 3/4 ≤ (D x).re) (small : B*C ≤ 1/4) :
    1/2 ≤ ‖avg (fun z => D z + T z*w z)‖ := by
  apply shear_mean
  · exact continuous_iff_continuousAt.mpr fun x =>
      ((d.add (t.mul v)).hol x (by simp [pb])).continuousAt.comp
        Complex.continuous_ofReal.continuousAt
  left
  intro x
  have bd := ((t.mul v).bound x (by simp [pb])).trans small
  have low := (abs_le.mp ((Complex.abs_re_le_norm _).trans bd)).1
  rw [Complex.add_re]
  linarith [lo x]

theorem translate_cancel {b A B : ℝ} {f D : ℂ → ℂ}
    (pb : 0 < b) (hf : Band b A f) (hd : Band b B D)
    (rf : RealLine f) (rd : RealLine D) (lb : 1/2 ≤ ‖avg D‖) :
    ∃ c : ℂ, c.im = 0 ∧ ‖c‖ ≤ 2*A ∧ avg (fun z => f z + c*D z) = 0 := by
  have nz := norm_pos_iff.mp (show 0 < ‖avg D‖ by linarith)
  refine ⟨-(avg f / avg D),by simp [Complex.div_im,avg_real rf,avg_real rd],?_,?_⟩
  · rw [norm_neg,norm_div]
    have h := hf.avg_bound pb
    have p := (norm_nonneg _).trans h
    rw [div_le_iff₀ (norm_pos_iff.mpr nz)]
    nlinarith [mul_le_mul_of_nonneg_left lb p]
  · rw [hf.avg_affine hd pb]
    field_simp
    ring

end RotationSeries

end PlasmaLean.Circular.Construction.Flow
