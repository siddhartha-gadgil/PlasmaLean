/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphRelSpatialStabilityPeakTilt
public import PlasmaLean.Design.CircularMovingTrace
public import PlasmaLean.Design.CircularMovingReal

/-! # Retaining the physical tangent vector in the moving metric comparison -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.CoilControl.Newton
open Set Filter Topology Fields MeasureTheory Real
open scoped ContDiff Interval NNReal

open Metric

open JetData

open PlasmaLean.Circular.Construction.Flow Persist
open scoped RealInnerProductSpace

namespace MetricSheet

variable {t m M β x y δ B : ℝ} {K Y : Map3} {S : MetricSheet t m M β}


theorem first_size (seed : MarkedSeed K Y x β) (eq : S.g = induced K Y)
    (real : S.g.RealBounds S.F δ B) (pd : 0 < δ) (z : ℝ × ℝ) :
    ‖fderiv ℝ K z (1,0)‖ ≤ √(B/δ) := by
  have id : S.g.det z * ‖fderiv ℝ K z (1,0)‖^2 = S.g.c z := by
    rw [eq,← real_inner_self_eq_norm_sq]
    let A := fderiv ℝ K z (1,0)
    let C := fderiv ℝ K z (0,1)
    let a := ⟪A,A⟫
    let b := ⟪A,C⟫
    let c := ⟪C,C⟫
    let D := a*c-b^2
    have pos : 0 < D := surface_gram_pos (seed.imm z)
    change (c/D*(a/D)-(-b/D)^2)*a = a/D
    rw [div_mul_div_comm,div_pow,neg_sq,← sq,← sub_div,mul_comm c a]
    change D / D^2 * a = a / D
    field_simp
  apply Real.le_sqrt_of_sq_le
  rw [le_div_iff₀ pd,mul_comm]
  exact (mul_le_mul_of_nonneg_right (real.determinant z).1 (sq_nonneg _)).trans
    (id.trans_le (real.top z))

theorem vector {b : ℝ} (eq : S.g = induced K Y)
    (r : S.g.RealBounds S.F δ B) (pd : 0 < δ) (pb : 0 < B) (ht : t ∈ Icc (0:ℝ) 1)
    (g : TiltGraph (S.g.H t) (S.g.V t) (1/2) 2 y b)
    (inside : ∀ z, (z,g.mom z) ∈ S.U.S) (z : ℝ × ℝ) :
    ∃ w ∈ Ioc (0:ℝ) (B+2), surfaceGrad K g.F z =
      w • fderiv ℝ K z (S.g.V t z (g.mom z),1) := by
  have lim := r.bounds pd pb ht
  let p := g.mom z
  have i : S.r^2 ≤ S.g.disc t z p := by
    have h := inside z
    rw [S.safe] at h
    exact h
  have pos := (sq_pos_of_pos S.pos).trans_le i
  obtain ⟨_,w,v⟩ := S.g.energy_branch (lim.pos z) pos
  have le : S.g.root t z p ≤ B+2 := Real.sqrt_le_iff.mpr
    ⟨by positivity,(sub_le_self _ (mul_nonneg (lim.pd z).le (sq_nonneg _))).trans (lim.max z)⟩
  refine ⟨_,⟨Real.sqrt_pos.mpr pos,le⟩,?_⟩
  rw [← induced_gradient K Y g.F z,← eq,← map_smul]
  congr 1
  have hj : fderiv ℝ g.F z (0,1) = -S.g.H t z p := g.hj z
  unfold components
  rw [hj]
  exact Prod.ext v (w.trans (mul_one _).symm)

end MetricSheet

end PlasmaLean.Circular.CoilControl.Newton
