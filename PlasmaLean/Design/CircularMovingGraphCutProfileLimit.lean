/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphCutProfileReadout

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
variable {A O W B E : Set Space} {c C M L : ℝ} {U : ℝ → Set Space}

theorem bad_fraction (n : Observes A O W B c C L E U) (o : Regular O)
    (po : 0 < volume.real O) (h : 1 ≤ L) (pm : 0 ≤ M)
    {bad : Set Space} (fin : volume bad ≠ ⊤) (size : volume.real bad ≤ M*L^2)
    {r : ℝ} (hr : r ∈ Icc (0:ℝ) 1) :
    volume.real (annulus U L r ∩ (bad ∪ (Dilation.back L ⁻¹' O)ᶜ)) ≤
      (M / volume.real O * L ^ (-(3/4):ℝ) + L ^ (-(1/12):ℝ)) * volume.real (annulus U L r) := by
  have pl := zero_lt_one.trans_le h
  have nj := annulus_empty_bound n.cuts h n.volume_eq hr
  rw [inter_union_distrib_left,add_mul]
  refine (measureReal_union_le _ _).trans (add_le_add ?_ nj)
  have z := annulus_volume n.cuts h hr
  have sub := n.cuts.outer
  rw [Dilation.volume_scale pl o.op.measurableSet] at sub
  refine (measureReal_mono inter_subset_right fin).trans (size.trans ?_)
  have pd : 0 < resolution L := Real.rpow_pos_of_pos pl _
  have q : 0 ≤ M / volume.real O * L ^ (-(3/4):ℝ) := by positivity
  refine (le_of_eq ?_).trans (mul_le_mul_of_nonneg_left
    ((mul_le_mul_of_nonneg_left sub.le pd.le).trans z) q)
  have e : L ^ (-(3/4):ℝ) * resolution L = L⁻¹ := by
    rw [resolution,← Real.rpow_add pl,show -(3/4:ℝ) + -(1/4) = -1 by norm_num,
      Real.rpow_neg_one]
  calc
    _ = M / volume.real O * L⁻¹ * (L^3 * volume.real O) := by field_simp
    _ = _ := by rw [← e]; ring

/-- Uniform over all measured radii, times, species and all bad sets of
the stated volume. No thickness or location assumption on the bad set. -/
theorem eventual_profiles (a : Regular A) (o : Regular O)
    (pa : 0 < volume.real A) (ma : volume.real A < volume.real O)
    (pc : 0 < c) (pm : 20 ≤ M) :
    ∀ᶠ L : ℝ in atTop, ∀ E U, ∀ n : Observes A O W B c C L E U,
    ∀ {T : ℝ} {hT : T ∈ Icc 15 15.01} {x : Retain.Layer T hT 0.01}
      {y : Retain.Layer T hT 0.009} {bad m h},
    volume bad ≠ ⊤ → volume.real bad ≤ M*L^2 →
    ProfileData x y M (Dilation.back L ⁻¹' A) (Dilation.back L ⁻¹' O) E bad m →
    ProfileReadout h U L m → ProfileMargins n.cuts.geometry x y h := by
  have p : 0 ≤ M := by linarith
  have z : Tendsto (fun L : ℝ => 2*M*(M / volume.real O * L ^ (-(3/4):ℝ) +
      L ^ (-(1/12):ℝ))) atTop (𝓝 0) := by
    simpa using (((tendsto_rpow_neg_atTop (by norm_num : (0:ℝ) < 3/4)).const_mul
      (M / volume.real O)).add (tendsto_rpow_neg_atTop
        (by norm_num : (0:ℝ) < 1/12))).const_mul (2*M)
  filter_upwards [eventually_ge_atTop 1,resolved (W := W) (B := B) (C := C) a o pa ma pc 0,
    z.eventually (gt_mem_nhds (by norm_num : (0:ℝ) < 0.001))] with L hL res le
  intro E U n T hT x y bad m h fin size data read
  obtain ⟨_,core,edge,_⟩ := res E U n
  apply profile_margins n.cuts hL pm data read core edge
  intro r hr
  refine (mul_le_mul_of_nonneg_left (bad_fraction n o (pa.trans ma) hL p fin size hr)
    (by positivity : 0 ≤ 2*M)).trans ?_
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right le.le measureReal_nonneg

end Cuts
end Persist.GraphMetric
end PlasmaLean.Circular.Construction.Flow
