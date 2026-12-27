/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphCutCubeMass

/-! # Local density for the additive directed correction -/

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
namespace Cuts

namespace Cube
open Bath.Burn.Retain
open scoped NNReal

/-- One cell and one thermal species. Number and scaled velocity moment
are on the full spatial domain. -/
structure Cell where
  F : Set Space
  ρ : ℝ → Space → ℝ
  J : ℝ → Space → Space

namespace Cell

def read (c : Cell) (D : Set Space) : ℝ → Sample := reading D c.F c.ρ c.J

def mean (c : Cell) (t : ℝ) := (mass c.F c.ρ t)⁻¹ • vector c.F c.J t

def density (c : Cell) (t : ℝ) := c.F.indicator
  (fun x => 2 * ⟪c.mean t,c.J t x⟫ - c.ρ t x * ‖c.mean t‖^2)

structure Valid (c : Cell) (W : Set Space) (V : ℝ) : Prop where
  reg : Regular c.F
  sub : c.F ⊆ W
  moments : Moments W V c.ρ c.J

variable {c : Cell} {V t : ℝ} {D W : Set Space}

theorem Valid.measurable (a : c.Valid W V) (ht : t ∈ I) :
    Measurable (c.density t) := by
  obtain ⟨_,_,_,b⟩ := a.moments.count
  have m := (b.density _ ht).1
  have j := a.moments.measurable _ ht
  unfold density
  apply Measurable.indicator _ a.reg.op.measurableSet
  fun_prop

theorem Valid.center (a : c.Valid W V) (pv : 0 ≤ V) (ht : t ∈ I) : ‖c.mean t‖ ≤ V :=
  ((a.moments.track a.reg a.reg a.sub).capped _ ht).center pv

theorem Valid.parts (a : c.Valid W V) (d : Regular D) (ht : t ∈ I) :
    IntegrableOn (fun x => 2 * ⟪c.mean t,c.J t x⟫) (D ∩ c.F) ∧
    IntegrableOn (fun x => c.ρ t x * ‖c.mean t‖^2) (D ∩ c.F) := by
  have h : D ∩ c.F ⊆ W := inter_subset_right.trans a.sub
  have j := a.moments.vector_int (d.inter a.reg) h ht
  have m := a.moments.count_int (d.inter a.reg) h ht
  exact ⟨(j.const_inner (c.mean t)).const_mul 2,m.mul_const _⟩

theorem Valid.integrable (a : c.Valid W V) (d : Regular D) (ht : t ∈ I) :
    IntegrableOn (c.density t) D := by
  unfold density
  rw [IntegrableOn,integrable_indicator_iff a.reg.op.measurableSet,
    IntegrableOn,Measure.restrict_restrict a.reg.op.measurableSet,inter_comm]
  obtain ⟨i,j⟩ := a.parts d ht
  exact i.sub j

theorem Valid.integral (a : c.Valid W V) (d : Regular D) (ht : t ∈ I) :
    mass D c.density t = (c.read D t).directed := by
  have j := a.moments.vector_int (d.inter a.reg) (inter_subset_right.trans a.sub) ht
  obtain ⟨i,k⟩ := a.parts d ht
  rw [mass,density,setIntegral_indicator a.reg.op.measurableSet,integral_sub i k,
    integral_const_mul,integral_inner j,integral_mul_const]
  rfl

theorem Valid.limit (a : c.Valid W V) (pv : 0 ≤ V) (ht : t ∈ I)
    {x : Space} {N : ℝ} (hx : c.ρ t x ∈ Icc (0:ℝ) N ∧ ‖c.J t x‖ ≤ c.ρ t x * V) :
    ‖c.density t x‖ ≤ 3*N*V^2 := by
  rcases hx with ⟨⟨h,j⟩,r⟩
  have s := a.center pv ht
  have k := h.trans j
  unfold density
  by_cases e : x ∈ c.F
  · rw [indicator_of_mem e]
    apply (norm_sub_le _ _).trans
    rw [norm_mul,norm_mul,Real.norm_eq_abs (2:ℝ),abs_of_pos (by norm_num : (0:ℝ) < 2),
      Real.norm_eq_abs (inner ℝ _ _),Real.norm_of_nonneg h,Real.norm_of_nonneg (sq_nonneg _)]
    have i := (abs_real_inner_le_norm (c.mean t) (c.J t x)).trans
      (mul_le_mul s (r.trans (mul_le_mul_of_nonneg_right j pv)) (norm_nonneg _) pv)
    linarith only [i,mul_le_mul j (pow_le_pow_left₀ (norm_nonneg _) s 2) (sq_nonneg _) k]
  rw [indicator_of_notMem e,norm_zero]
  positivity

theorem zero_of_quiet {x : Space}
    (u : x ∈ c.F → ∀ᵐ y ∂volume.restrict c.F, c.J t y = 0) :
    c.density t x = 0 := by
  by_cases h : x ∈ c.F
  · have z : vector c.F c.J t = 0 :=
      (integral_congr_ae (u h)).trans (integral_zero _ _)
    simp [density,mean,indicator_of_mem h,z]
  rw [density,indicator_of_notMem h]

end Cell

end Cube
end Cuts
end Persist.GraphMetric
end PlasmaLean.Circular.Construction.Flow
