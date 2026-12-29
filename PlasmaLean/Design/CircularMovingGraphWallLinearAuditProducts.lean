/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphWallLinearAuditCurl

/-! # Products in local transport identities -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow
open Set Filter Topology Fields MeasureTheory Real
open scoped Interval
open PolynomialField Vacuum Design.RationalStellarator Real Rotation
open Harmonic Axis Control Forms Contract CircleEquation
open PlasmaLean.Circular.CoilControl.Newton

namespace Persist.GraphMetric
open PhaseData Frequency CoilControl CoilControl.SmoothBoundary CurvedFace
open scoped RealInnerProductSpace ContDiff
open Fields.QSRank
namespace WallLinear
open WallClose

namespace Audit

variable {D : Set Space} {d : Space → ℝ} {B V : Space → Space}

open Metric
variable {X Q : ShellL2 D} {w : L2box D ℝ} {φ : Space → ℝ}

theorem test_int {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {f : Space → E}
    (m : MemLp f 2 (volume.restrict D)) (x : L2box D E) :
    Integrable (fun y => ⟪x y,f y⟫) (volume.restrict D) :=
  (L2.integrable_inner (𝕜 := ℝ) x (m.toLp f)).congr
    (m.coeFn_toLp.mono fun _ h => by dsimp; rw [h])

theorem scale_int {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (m : MemLp φ 2 (volume.restrict D)) (x : L2box D E) :
    Integrable (fun y => φ y • x y) (volume.restrict D) := by
  apply (m.norm.integrable_mul (Lp.memLp x).norm).mono'
    (m.aestronglyMeasurable.smul (Lp.memLp x).aestronglyMeasurable)
  filter_upwards with y
  exact (norm_smul _ _).le

theorem transport_field (s : WallPath.Side D B) (X Q : ShellL2 D) (w : L2box D ℝ) :
    ∃ R : ShellL2 D, ∀ᵐ y ∂volume.restrict D,
      R y = Q y + fderiv ℝ B y (X y) + w y • B y := by
  obtain ⟨Ω,op,sub,h⟩ := s.ext
  obtain ⟨F,c,_,e⟩ := cut_regular s.cp op sub (by norm_num) h
  obtain ⟨M,_,b⟩ := background_bound s
  have a : MemLp (fun y => fderiv ℝ F y (X y)) 2 (volume.restrict D) := by
    apply ((Lp.memLp X).norm.const_mul M).mono'
    · have ce : Continuous (fun p : (Space →L[ℝ] Space) × Space => p.1 p.2) := by fun_prop
      exact ce.comp_aestronglyMeasurable
        ((c.continuous_fderiv one_ne_zero).aestronglyMeasurable.prodMk (Lp.memLp X).aestronglyMeasurable)
    filter_upwards [ae_restrict_mem s.md] with y hy
    rw [(e y (subset_closure hy)).fderiv_eq]
    exact (ContinuousLinearMap.le_opNorm _ _).trans
      (mul_le_mul_of_nonneg_right (b y hy).2.2 (norm_nonneg _))
  have d : MemLp (fun y => w y • F y) 2 (volume.restrict D) := by
    apply ((Lp.memLp w).norm.const_mul M).mono'
      ((Lp.memLp w).aestronglyMeasurable.smul c.continuous.aestronglyMeasurable)
    filter_upwards [ae_restrict_mem s.md] with y hy
    change ‖w y • F y‖ ≤ M * ‖w y‖
    rw [(e y (subset_closure hy)).eq_of_nhds,norm_smul,mul_comm]
    exact mul_le_mul_of_nonneg_right (b y hy).2.1 (norm_nonneg _)
  let m := ((Lp.memLp Q).add a).add d
  refine ⟨m.toLp _,?_⟩
  filter_upwards [ae_restrict_mem s.md,m.coeFn_toLp] with y hy eq
  rw [eq]
  simp only [Pi.add_apply,(e y (subset_closure hy)).fderiv_eq,(e y (subset_closure hy)).eq_of_nhds]

theorem advect_mem (s : WallPath.Side D B) (c : ContDiff ℝ 1 φ) :
    MemLp (fun y => fderiv ℝ φ y (B y)) 2 (volume.restrict D) := by
  obtain ⟨Ω,op,sub,h⟩ := s.ext
  obtain ⟨F,r,_,e⟩ := cut_regular s.cp op sub (by norm_num) h
  apply (mem s.cp ((c.continuous_fderiv one_ne_zero).clm_apply r.continuous)).ae_eq
  filter_upwards [ae_restrict_mem s.md] with y hy
  rw [(e y (subset_closure hy)).eq_of_nhds]

def advect (B : Space → Space) (X R : ShellL2 D) (φ : Space → ℝ) (y : Space) :=
  fderiv ℝ φ y (B y) • X y + φ y • R y

theorem advect_int (s : WallPath.Side D B) (X R : ShellL2 D) (c : ContDiff ℝ 1 φ) :
    Integrable (advect B X R φ) (volume.restrict D) :=
  (scale_int (advect_mem s c) X).add (scale_int (mem s.cp c.continuous) R)

end Audit
end WallLinear
end Persist.GraphMetric
end PlasmaLean.Circular.Construction.Flow
