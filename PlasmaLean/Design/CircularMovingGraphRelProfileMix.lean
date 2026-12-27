/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelProfileWindow

/-! # Radial calibration of electron and helium profiles -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel
open Fields MeasureTheory Set Filter Topology Real Metric
open scoped ContDiff

structure Profile (m cap : ℝ) where
  density : Space → ℝ
  window : WindowDensity m cap density
  unit : (∫ x, density x) = 1

namespace Profile

variable {m cap : ℝ}

def mean (p : Profile m cap) (F : ℝ → ℝ) :=
  ∫ x, p.density x * F (shellK m x)

/-- Exactly realize a scalar observation between two energy levels by
balancing the signed excesses of smooth radial windows. -/
theorem calibrate (hm : 0 < m) {r s target : ℝ} {F : ℝ → ℝ}
    (hr : r ∈ Ico 0 cap) (hs : s ∈ Ico 0 cap)
    (fr : F r < target) (fs : target < F s)
    (c : ∀ k : ℝ, 0 ≤ k → ContinuousAt F k) :
    ∃ p : Profile m cap, p.mean F = target := by
  have cf : Continuous (F ∘ shellK m) :=
    continuous_iff_continuousAt.mpr fun x =>
      (c _ (shellK_nonneg m x)).comp (shellK_smooth hm).continuous.continuousAt
  obtain ⟨f,a,u,h⟩ := WindowDensity.positive hm hr
    (F := fun k => target-F k) (continuousAt_const.sub (c r hr.1)) (sub_pos.mpr fr)
    (continuous_const.sub cf)
  obtain ⟨g,b,v,j⟩ := WindowDensity.positive hm hs
    (F := fun k => F k-target) ((c s hs.1).sub continuousAt_const) (sub_pos.mpr fs)
    (cf.sub continuous_const)
  let A := ∫ x, f x*(target-F (shellK m x))
  let B := ∫ x, g x*(F (shellK m x)-target)
  let w (x) := B*f x + A*g x
  have z : WindowDensity m cap w := (a.scale j.le).add (b.scale h.le)
  have pw : 0 < ∫ x, w x := by
    unfold w
    rw [integral_add (a.integrable.const_mul _) (b.integrable.const_mul _),
      integral_const_mul,integral_const_mul]
    exact add_pos (mul_pos j u) (mul_pos h v)
  let t := (∫ x, w x)⁻¹
  have pt := inv_pos.mpr pw
  have zero : (∫ x, w x * (F (shellK m x)-target)) = 0 := by
    have l := (a.product (show Continuous (fun x => target-F (shellK m x)) from
      continuous_const.sub cf)).const_mul (-B)
    have d := (b.product (show Continuous (fun x => F (shellK m x)-target) from
      cf.sub continuous_const)).const_mul A
    have eq (x) : w x * (F (shellK m x)-target) =
        -B*(f x*(target-F (shellK m x))) + A*(g x*(F (shellK m x)-target)) := by
      unfold w; ring
    simp_rw [eq]
    rw [integral_add l d,integral_const_mul,integral_const_mul]
    change -B*A + A*B = 0
    ring
  have norm : (∫ x, t*w x) = 1 := by
    rw [integral_const_mul]; exact inv_mul_cancel₀ pw.ne'
  refine ⟨⟨_,z.scale pt.le,norm⟩,?_⟩
  change (∫ x, t*w x * F (shellK m x)) = target
  have f1 : Integrable (fun x => w x * F (shellK m x)) := z.product cf
  simp_rw [mul_sub] at zero
  rw [integral_sub f1 (z.integrable.mul_const target),integral_mul_const] at zero
  simp_rw [mul_assoc t]
  rw [integral_const_mul,sub_eq_zero.mp zero,← mul_assoc,← integral_const_mul,norm,one_mul]

end Profile

end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel
