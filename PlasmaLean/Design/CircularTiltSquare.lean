/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularTiltTest
public import PlasmaLean.Design.CircularTiltConvex

/-! # Period comparison by testing at a single extremum -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.CoilControl
open Set Filter Topology Fields MeasureTheory Real
open scoped Interval

namespace TiltGraph
variable {H V : ℝ × ℝ → ℝ → ℝ} {l L ω η b e : ℝ}
    (X : TiltGraph H V l L ω b) (Y : TiltGraph H V l L η e)

variable {m M : ℝ}

theorem one_side (hl : 0 < l) (hm : 0 < m) (hM : 0 < M)
    (d : Curvature X Y m M) :
    m/2*l^2*(e-b)^2 ≤ -((e-b)*ω+(Y.c-X.c)) ∧
    -((e-b)*ω+(Y.c-X.c)) ≤ M/2*L^2*(e-b)^2 := by
  obtain ⟨z,h,v⟩ := X.test Y 0
  simp only [zero_mul,add_zero] at h v
  obtain ⟨lo,up,_⟩ := tilt_convex hm.le (d.diff z) (d.curv z)
  change _ ≤ remainder X Y z at lo
  change remainder X Y z ≤ _ at up
  rw [h,mul_pow] at lo up
  rw [← v,neg_neg]
  have j : X.jac z ∈ Icc l L := X.bound z
  have a := pow_le_pow_left₀ hl.le j.1 2
  have b' := pow_le_pow_left₀ (hl.le.trans j.1) j.2 2
  constructor
  · linarith [mul_le_mul_of_nonneg_left a (show 0 ≤ m*(e-b)^2 by positivity)]
  · linarith [mul_le_mul_of_nonneg_left b' (show 0 ≤ M*(e-b)^2 by positivity)]

theorem quadratic (hl : 0 < l) (hm : 0 < m) (hM : 0 < M)
    (d : Curvature X Y m M) :
    m*l^2*(e-b)^2 ≤ (e-b)*(η-ω) ∧ (e-b)*(η-ω) ≤ M*L^2*(e-b)^2 := by
  obtain ⟨a,u⟩ := X.one_side Y hl hm hM d
  obtain ⟨b',v⟩ := Y.one_side X hl hm hM d.flip
  constructor <;> linarith

end TiltGraph

end PlasmaLean.Circular.CoilControl
