/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphBurnRetainSpatialMargin
public import PlasmaLean.Design.CircularMovingGraphCutResolution

/-! # Finite-resolution kinetic profiles -/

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



open Burn.Operating Bath.Burn Bath.Burn.Retain

/-- Moments in units of the design electron density and velocity scaled
by the square root of the species mass divided by three keV in joules. -/
structure Moment where
  n : Space → ℝ
  j : Space → Space
  e : Space → ℝ

def avg {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] (D : Set Space)
    (f : Space → X) := (volume.real D)⁻¹ • ∫ x in D, f x

def Moment.density (m : Moment) (D : Set Space) := (10:ℝ)^20 * avg D m.n
def Moment.temperature (m : Moment) (D : Set Space) :=
  avg D m.e / avg D m.n - (‖avg D m.j‖ / avg D m.n)^2

variable {D E A O W : Set Space} {M N T : ℝ} {m : Moment}

structure MomentBound (m : Moment) (E : Set Space) (M : ℝ) : Prop where
  n : Measurable m.n
  j : Measurable m.j
  e : Measurable m.e
  bounded : ∀ᵐ x ∂volume.restrict E, ‖m.n x‖ ≤ M ∧ ‖m.j x‖ ≤ M ∧ ‖m.e x‖ ≤ M

def Matched (m : Moment) (N T : ℝ) (A : Set Space) :=
  ∀ᵐ x ∂volume.restrict A, m.n x = N ∧ m.j x = 0 ∧ m.e x = N*T

theorem average_error {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
    {f : Space → X} {a : X} [MeasurableSpace X] [BorelSpace X] (mf : Measurable f)
    [SecondCountableTopology X]
    (p : 0 < volume.real D) (fin : volume D ≠ ⊤) (md : MeasurableSet D)
    (hw : MeasurableSet W) (b : ∀ᵐ x ∂volume.restrict D, ‖f x‖ ≤ M)
    (e : ∀ᵐ x ∂volume.restrict (D \ W), f x = a)
    (pa : ‖a‖ ≤ M) :
    ‖avg D f - a‖ ≤ 2*M*volume.real (D ∩ W) / volume.real D := by
  have i := IntegrableOn.of_bound (lt_top_iff_ne_top.mpr fin) mf.aestronglyMeasurable M b
  have j : IntegrableOn (fun _ => a) D := integrableOn_const fin
  have z : avg D f - a = (volume.real D)⁻¹ • ∫ x in D, f x - a := by
    rw [integral_sub i j,setIntegral_const,smul_sub,inv_smul_smul₀ p.ne',avg]
  rw [z,norm_smul,Real.norm_of_nonneg (inv_pos.mpr p).le,inv_mul_eq_div]
  apply div_le_div_of_nonneg_right _ p.le
  let g := (D ∩ W).indicator (fun _ => 2*M)
  have ig : Integrable g volume := (integrable_indicator_iff (md.inter hw)).mpr
    (integrableOn_const (measure_ne_top_of_subset inter_subset_left fin))
  refine (norm_integral_le_of_norm_le (ig.mono_measure Measure.restrict_le_self) ?_).trans ?_
  · have v := ae_restrict_iff' (md.diff hw) |>.mp e
    filter_upwards [b,ae_restrict_mem md,ae_restrict_of_ae v] with x hx dx ex
    by_cases w : x ∈ W
    · rw [show g x = 2*M from indicator_of_mem (show x ∈ D ∩ W from ⟨dx,w⟩) _]
      exact (norm_sub_le _ _).trans (by linarith)
    rw [ex ⟨dx,w⟩,sub_self,norm_zero]
    exact indicator_nonneg (fun _ _ => by linarith [norm_nonneg a]) _
  refine (setIntegral_le_integral ig (ae_of_all _ (fun _ =>
    indicator_nonneg (fun _ _ => by linarith [norm_nonneg a]) _))).trans ?_
  unfold g
  rw [integral_indicator (md.inter hw),setIntegral_const,smul_eq_mul,mul_comm]


private theorem centered {n e j : ℝ} (pn : 0.3 ≤ N) (pt : T ∈ Icc 0 20)
    (a : |n-N| ≤ 0.001) (b : |e-N*T| ≤ 0.001) (c : |j| ≤ 0.001) :
    T-0.25 ≤ e/n - (j/n)^2 ∧ e/n - (j/n)^2 ≤ T+0.25 := by
  rw [abs_le] at a b
  have p : 0.299 ≤ n := by linarith
  have z : 0 < n := by linarith
  have t : |e/n-T| ≤ 0.1 := by
    rw [abs_le,le_sub_iff_add_le,sub_le_iff_le_add,le_div_iff₀ z,div_le_iff₀ z]
    constructor <;> nlinarith [pt.1,pt.2,mul_le_mul_of_nonneg_right a.1 pt.1,
      mul_le_mul_of_nonneg_right a.2 pt.1]
  have q : |j/n| ≤ 0.01 := by
    rw [abs_div,abs_of_pos z,div_le_iff₀ z]
    linarith
  have w := pow_le_pow_left₀ (abs_nonneg _) q 2
  rw [sq_abs] at w
  rw [abs_le] at t
  constructor <;> linarith [sq_nonneg (j/n)]

theorem moment_error (md : MeasurableSet D) (bd : Bornology.IsBounded D) (sub : D ⊆ E) (pd : 0 < volume.real D)
    (h : MomentBound m E M) (w : MeasurableSet W)
    (pm : 20 ≤ M) (pn : N ∈ Icc 0.3 1) (pt : T ∈ Icc 0 20)
    (agree : Matched m N T (D \ W))
    (small : 2*M*volume.real (D ∩ W) ≤ 0.001 * volume.real D) :
    10^20*N - 5*10^18 ≤ m.density D ∧
    T-0.25 ≤ m.temperature D ∧ m.temperature D ≤ T+0.25 := by
  have b := h.bounded.filter_mono (ae_mono (Measure.restrict_mono sub le_rfl))
  have r := (div_le_iff₀ pd).mpr small
  have a := (average_error h.n pd bd.measure_lt_top.ne md w
    (b.mono fun _ hx => hx.1) (agree.mono fun _ hx => hx.1)
    (by rw [Real.norm_eq_abs,abs_le]; constructor <;> linarith [pn.1,pn.2])).trans r
  have e := (average_error h.e pd bd.measure_lt_top.ne md w
    (b.mono fun _ hx => hx.2.2) (agree.mono fun _ hx => hx.2.2)
    (by rw [Real.norm_eq_abs,abs_le]; constructor <;> nlinarith [pn.1,pn.2,pt.1,pt.2])).trans r
  have j := (average_error h.j pd bd.measure_lt_top.ne md w
    (b.mono fun _ hx => hx.2.1) (agree.mono fun _ hx => hx.2.1)
    (by rw [norm_zero]; linarith)).trans r
  rw [sub_zero] at j
  rw [Real.norm_eq_abs] at a e
  refine ⟨?_,centered pn.1 pt a e (by rwa [abs_norm])⟩
  unfold Moment.density
  linarith [(abs_le.mp a).1]

end Cuts
end Persist.GraphMetric
end PlasmaLean.Circular.Construction.Flow
