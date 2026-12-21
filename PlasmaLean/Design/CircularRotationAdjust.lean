/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularRotationMean
public import PlasmaLean.Design.CircularRotationBand

/-! # The normal constant determined by the mean shear -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow
open Set Filter Topology Fields MeasureTheory Real
open scoped Interval
open PolynomialField Vacuum Design.RationalStellarator Real Rotation
open Harmonic Axis Control Forms Contract CircleEquation
open PlasmaLean.Circular.CoilControl.Newton

namespace RotationSeries

def RealLine (f : ℂ → ℂ) := ∀ x : ℝ, (f x).im = 0

theorem RealLine.sum {f g : ℂ → ℂ} (hf : RealLine f) (hg : RealLine g) :
    RealLine (fun z => f z + g z) := fun x => by simp [hf x,hg x]

theorem RealLine.prod {f g : ℂ → ℂ} (hf : RealLine f) (hg : RealLine g) :
    RealLine (fun z => f z * g z) := fun x => by simp [Complex.mul_im,hf x,hg x]

theorem adjust {b A B M : ℝ} {f v T : ℂ → ℂ}
    (p : 0 < b) (hf : Band b A f) (hv : Band b B v) (ht : Band b M T)
    (rf : RealLine f) (rv : RealLine v) (rt : RealLine T) (nz : avg T ≠ 0) :
    ∃ c : ℂ, c.im = 0 ∧ ‖c‖ ≤ (A + M*B)/‖avg T‖ ∧
      avg (fun z => f z + T z * (v z + c)) = 0 := by
  let g := fun z => f z + T z * v z
  have bg : Band b (A+M*B) g := hf.add (ht.mul hv)
  have rg : RealLine g := rf.sum (rt.prod rv)
  let c := -(avg g / avg T)
  refine ⟨c,?_,?_,?_⟩
  · simp [c,Complex.div_im,avg_real rg,avg_real rt]
  · rw [show ‖c‖ = ‖avg g‖ / ‖avg T‖ by simp [c] ]
    exact div_le_div_of_nonneg_right (bg.avg_bound p) (norm_nonneg _)
  · rw [show (fun z => f z + T z * (v z + c)) = (fun z => g z + c*T z) by
          funext z; unfold g; ring,bg.avg_affine ht p c]
    unfold c
    field_simp
    ring

end RotationSeries

end PlasmaLean.Circular.Construction.Flow
