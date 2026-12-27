/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelColumnAdjointFieldStep

/-! # An exact step decomposition of the released electric field -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Column.Change
open Fields MeasureTheory Set Filter Topology Real Metric Planar
open scoped RealInnerProductSpace ContDiff NNReal Convolution
open Rel.Kernel


/-- Half the transverse rotation of the incident jump. -/
def amplitude (A B : Space) : Space := !₂[(B 1 - A 1)/2,(A 0 - B 0)/2,0]

theorem step_electric {H : ℝ → Space} {A B : Space}
    (h : ∀ z, H z = if z < 0 then A else B) (x : ℝ × ℝ) :
    Line.electric H 0 x =
      step (-1) x • amplitude A B + step 1 x • (-amplitude A B) := by
  by_cases l : x.2-x.1 < 0 <;> by_cases r : x.2+x.1 < 0 <;>
    ext i <;> fin_cases i <;>
      simp [Line.electric,Line.recoverE,Line.p₀,Line.m₀,Line.p₁,Line.m₁,Line.normal,
        Line.mode,Line.driven,step,wave,amplitude,h,← sub_eq_add_neg,l,r] <;> ring

theorem FrontApprox.charged {H : ℝ → Space} {A B : Space}
    (h : ∀ z, H z = if z < 0 then A else B) (q : ℝ) {Y : Screen}
    {K : ℝ≥0} (j : LipschitzWith K Y) :
    FrontApprox (fun x => q • (Line.electric H 0 x + (Y x).1)) := by
  have v : LipschitzWith (‖q‖₊ * K) (fun x => q • (Y x).1) := by
    apply LipschitzWith.of_dist_le_mul
    intro x y
    rw [dist_eq_norm,← smul_sub,norm_smul,NNReal.coe_mul,coe_nnNorm,mul_assoc]
    exact mul_le_mul_of_nonneg_left ((norm_fst_le (Y x - Y y)).trans
      (by rw [← dist_eq_norm]; exact j.dist_le_mul x y)) (norm_nonneg _)
  have c := ((FrontApprox.single (.inl rfl) (q • amplitude A B)).add
    (FrontApprox.single (.inr rfl) (q • (-amplitude A B)))).add (driven v)
  convert c using 1
  funext x
  rw [step_electric h,smul_add,smul_add,smul_comm q,smul_comm q (step 1 x)]

end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Column.Change
