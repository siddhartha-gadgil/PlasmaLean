/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Theory.Fields.QSBallEstimate
public import PlasmaLean.Design.CircularMovingGraphRelMatchedRayKernel

/-! # Two regular formulas for the segment integral -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
open Fields MeasureTheory Set Filter Topology Metric
open Bath.Burn Bath.Burn.Rel
open scoped NNReal ENNReal ContDiff RealInnerProductSpace

open Layer
namespace Matched

namespace Ray
open Vacuum QSRank


/-- If z = t b + (1-t) y, recover b at a nonzero weight t. -/
def base (t : ℝ) (z y : Space) := t⁻¹ • (z - (1-t) • y)

theorem base_eq {t : ℝ} (p : t ≠ 0) (z y : Space) :
    t • base t z y + (1-t) • y = z := by
  rw [base,smul_inv_smul₀ p,sub_add_cancel]

theorem base_flip {t : ℝ} (p : t ≠ 0) (q : 1-t ≠ 0) (z y : Space) :
    base (1-t) z (base t z y) = y := by
  have e := base_eq p z y
  rw [base,sub_sub_cancel,show z-t • base t z y = (1-t) • y from
    sub_eq_iff_eq_add'.mpr e.symm,inv_smul_smul₀ q]

theorem base_one (z y : Space) : base 1 z y = z := by simp [base]

theorem centre {t : ℝ} (p : t ≠ 0) (z y : Space) :
    base t z y = y + t⁻¹ • (z-y) := by
  apply (smul_right_injective Space p)
  change t • base t z y = t • (y + t⁻¹ • (z-y))
  rw [base,smul_inv_smul₀ p,smul_add,smul_inv_smul₀ p,sub_smul,one_smul]
  abel

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

def slice (g : Space → Space → E) (t : ℝ) (z : Space) :=
  ∫ y : Space, (t⁻¹)^3 • g (base t z y) y

/-- The two Jacobian factors cancel the cost of exchanging the two
endpoints of a segment in three dimensions. -/
theorem slice_flip (g : Space → Space → E) {t : ℝ} (p : 0 < t) (q : 0 < 1-t) (z : Space) :
    slice g t z = slice (Function.swap g) (1-t) z := by
  let a := t / (1-t)
  have pa : 0 < a := div_pos p q
  let G := fun b => g b (base (1-t) z b)
  have h : (∫ y, G (base t z y)) = a^3 • ∫ b, G b := by
    have e (y : Space) : base t z y = t⁻¹ • z - a⁻¹ • y := by
      rw [base,smul_sub,smul_smul,show a⁻¹ = t⁻¹ * (1-t) by
        rw [show a = t/(1-t) by rfl,inv_div,div_eq_mul_inv,mul_comm]]
    simp_rw [e]
    have l := Measure.integral_comp_inv_smul_of_nonneg volume
      (fun x => G (t⁻¹ • z - x)) pa.le
    rw [integral_sub_left_eq_self G volume] at l
    simpa [Space] using l
  have k (y : Space) : G (base t z y) = g (base t z y) y := by
    simp only [G,base_flip p.ne' q.ne']
  simp_rw [k] at h
  rw [slice,slice,integral_smul,integral_smul,h,smul_smul,← mul_pow]
  have d : t⁻¹ * a = (1-t)⁻¹ := by unfold a; field_simp
  rw [d]

/-- At s=0 all mass is at b. At s=1 it is at y. Each formula is
regular right up to its own endpoint. -/
def mix (g : Space → Space → E) (p : ℝ × Space) :=
  if p.1 < 1 then slice g (1-p.1) p.2 else slice (Function.swap g) p.1 p.2

theorem start (g : Space → Space → E) {s : ℝ} (p : s < 1) (z : Space) :
    mix g (s,z) = slice g (1-s) z := ite_eq_left p

theorem finish (g : Space → Space → E) {s : ℝ} (q : 0 < s) (z : Space) :
    mix g (s,z) = slice (Function.swap g) s z := by
  by_cases p : s < 1
  · have h := slice_flip g (sub_pos.mpr p) (by simpa using q) z
    rw [sub_sub_cancel] at h
    exact (start g p z).trans h
  · exact ite_eq_right p

end Ray

end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
