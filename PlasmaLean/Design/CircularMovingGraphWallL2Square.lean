/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphWallBuffer
public import PlasmaLean.Design.CircularMovingGraphMovedFramePair

/-! # Square-integrable scalar heights on a fixed chart -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow
open Set Filter Topology Fields MeasureTheory Real
open scoped Interval
open PolynomialField Vacuum Design.RationalStellarator Real Rotation
open Harmonic Axis Control Forms Contract CircleEquation
open PlasmaLean.Circular.CoilControl.Newton

open PhaseData Stress Metric Persist

namespace Persist.GraphMetric.WallL2

open CoilControl SmoothBoundary Frequency CurvedFace Fields.QSRank
open scoped Classical ComplexConjugate RealInnerProductSpace ContDiff ENNReal

/-- The hypotheses only concern square integrability in the reference
labels. Arbitrary representatives outside the fundamental cell are allowed. -/
abbrev Square (f : Label) := MemLp f 2 cellMeasure

def mass (f : Label) := ∫ q, f q ^ 2 ∂cellMeasure

abbrev Surface := Lp ℝ 2 cellMeasure

variable {f g : Label}

theorem ae_cell : ∀ᵐ q ∂cellMeasure, q ∈ angularCell := by
  have e : cellMeasure = (volume : Measure Plane).restrict angularCell := by
    rw [cellMeasure,Measure.restrict_congr_set Ioc_ae_eq_Icc,Measure.prod_restrict,
      Measure.volume_eq_prod ℝ ℝ]
    rfl
  rw [e]
  exact ae_restrict_mem (isCompact_Icc.prod isCompact_Icc).measurableSet

theorem bounded {E : Type*} [NormedAddCommGroup E] {h : Plane → E} (c : Continuous h) :
    ∃ C : ℝ, 0 < C ∧ ∀ᵐ q ∂cellMeasure, ‖h q‖ ≤ C := by
  have cp : IsCompact angularCell := isCompact_Icc.prod isCompact_Icc
  obtain ⟨M,b⟩ := cp.exists_bound_of_continuousOn c.continuousOn
  exact ⟨max M 1,zero_lt_one.trans_le (le_max_right _ _),
    ae_cell.mono fun q hq => (b q hq).trans (le_max_left _ _)⟩

theorem mem {E : Type*} [NormedAddCommGroup E] {h : Plane → E} (c : Continuous h)
    (p : ℝ≥0∞) : MemLp h p cellMeasure := by
  obtain ⟨C,_,b⟩ := bounded c
  exact MemLp.of_bound c.aestronglyMeasurable C b

theorem mul_mem (h : Square f) (c : Continuous g) : Square (fun q => f q * g q) :=
  h.fun_mul (mem c ∞)

theorem mul_int (h : Square f) (c : Continuous g) :
    Integrable (fun q => f q * g q) cellMeasure := h.integrable_mul (mem c 2)

theorem pairing (h : Square f) (k : Square g) :
    ⟪h.toLp f,k.toLp g⟫ = ∫ q, f q * g q ∂cellMeasure := by
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [h.coeFn_toLp,k.coeFn_toLp] with q eq er
  rw [eq,er,Real.inner_apply,mul_comm]

theorem norm_sq (h : Square f) : ‖h.toLp f‖ ^ 2 = mass f := by
  rw [← real_inner_self_eq_norm_sq,pairing,mass]
  simp only [sq]

theorem mass_nonneg (f : Label) : 0 ≤ mass f := integral_nonneg fun _ => sq_nonneg _

theorem mass_sub (h : Square f) (k : Square g) :
    mass (f-g) = mass f + mass g - 2 * ∫ q, f q * g q ∂cellMeasure := by
  rw [← norm_sq h,← norm_sq k,← pairing h k,← norm_sq (h.sub k),MemLp.toLp_sub h k,
    norm_sub_sq_real]
  ring

theorem mass_sub_le (h : Square f) (k : Square g) :
    mass (f-g) ≤ 2*mass f + 2*mass g := by
  rw [← norm_sq h,← norm_sq k,← norm_sq (h.sub k),MemLp.toLp_sub h k]
  have a := norm_sub_le (h.toLp f) (k.toLp g)
  exact (pow_le_pow_left₀ (norm_nonneg _) a 2).trans (by
    nlinarith only [sq_nonneg (‖h.toLp f‖ - ‖k.toLp g‖)])

theorem dense (h : Square f) {ε : ℝ} (pe : 0 < ε) :
    ∃ g : Label, Continuous g ∧ mass (f-g) < ε := by
  have pos := sqrt_pos.mpr (half_pos pe)
  obtain ⟨g,_,le,c,k⟩ := h.exists_hasCompactSupport_eLpNorm_sub_le
    (by norm_num) (ENNReal.ofReal_pos.mpr pos).ne'
  refine ⟨g,c,?_⟩
  rw [← norm_sq (h.sub k),Lp.norm_toLp]
  have b := ENNReal.toReal_mono ENNReal.ofReal_ne_top le
  rw [ENNReal.toReal_ofReal pos.le] at b
  exact (pow_le_pow_left₀ ENNReal.toReal_nonneg b 2).trans_lt
    (by rw [sq_sqrt (half_pos pe).le]; exact half_lt_self pe)

end Persist.GraphMetric.WallL2
end PlasmaLean.Circular.Construction.Flow
