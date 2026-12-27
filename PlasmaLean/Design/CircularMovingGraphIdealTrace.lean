/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphIdealDisplacement
public import PlasmaLean.Design.CircularMovingGraphHarmonicShape
public import PlasmaLean.Design.CircularMovingPolynomialCoercivity

/-! # Ideal energy control outside a finite band of interface frequencies -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow
open Set Filter Topology Fields MeasureTheory Real
open scoped Interval
open PolynomialField Vacuum Design.RationalStellarator Real Rotation
open Harmonic Axis Control Forms Contract CircleEquation
open PlasmaLean.Circular.CoilControl.Newton

open PhaseData Stress Metric Persist

namespace Persist.LocalEnergy

open CoilControl SmoothBoundary Frequency

/-- The trace term removed by the positive mass shift is of order zero. -/
theorem shift_bound (i : CurvedFace) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ (S : Finset FaceMode) (a : FaceMode → ℂ) (h : Label),
      (∀ q, facePoly S a q = (h q : ℂ)) →
      weightedRow i h h - normalWork i h h ≤ D * (∑ k ∈ S, ‖a k‖^2) := by
  have cp : IsCompact angularCell := isCompact_Icc.prod isCompact_Icc
  have ca : Continuous i.area := jac_cont i.toClockFace
  have cj := ca.mul ((continuous_const (y := (1:ℝ))).sub i.jump_cont)
  obtain ⟨M,b⟩ := cp.exists_bound_of_continuousOn cj.continuousOn
  refine ⟨|M| * (2*π)^2,by positivity,?_⟩
  intro S a h eq
  have ch : Continuous h := by
    simpa only [Function.comp_def,eq,Complex.ofReal_re] using
      Complex.continuous_re.comp (facePoly_cont S a)
  have parseval : SmoothBoundary.cell (fun q => h q ^ 2) = (2*π)^2 * (∑ k ∈ S, ‖a k‖^2) := by
    simpa only [eq,Complex.ofReal_re,Complex.ofReal_im,zero_pow (by norm_num : 2 ≠ 0),
      add_zero] using cell_face_parseval S a
  have cs : Continuous (massShift i h) :=
    (continuous_const.sub i.jump_cont).mul ch
  erw [← massShift_work i ch ch,weightedRow,mul_assoc,← parseval,cell_eq (ch.pow 2),
    ← integral_const_mul]
  apply integral_mono_ae (cell_integrable ((ca.mul ch).mul cs))
    (cell_integrable (continuous_const.mul (ch.pow 2)))
  have m : cellMeasure = (volume : Measure Plane).restrict angularCell := by
    rw [cellMeasure,Measure.restrict_congr_set Ioc_ae_eq_Icc,Measure.prod_restrict,
      Measure.volume_eq_prod ℝ ℝ]
    rfl
  rw [m]
  filter_upwards [ae_restrict_mem cp.measurableSet] with q hq
  have le : i.area q * (1-i.jump q) ≤ |M| :=
    (le_abs_self _).trans ((b q hq).trans (le_abs_self _))
  change i.area q * h q * ((1-i.jump q) * h q) ≤ |M| * h q ^ 2
  exact le_trans (le_of_eq (by ring)) (mul_le_mul_of_nonneg_right le (sq_nonneg (h q)))

/-- The finite band correction, counting only frequencies below the cutoff. -/
def lowMass (N : ℝ) (S : Finset FaceMode) (a : FaceMode → ℂ) : ℝ :=
  ∑ k ∈ S, if R k 0 < N then ‖a k‖^2 else 0

private theorem absorb_shift {N C D : ℝ}
    (le : 2*C*D ≤ N) (S : Finset FaceMode) (a : FaceMode → ℂ) :
    C * (D * (∑ k ∈ S, ‖a k‖^2)) ≤ modeMass S a / 2 + C*D*lowMass N S a := by
  rw [modeMass,lowMass,Finset.mul_sum,Finset.mul_sum,Finset.sum_div,Finset.mul_sum,
    ← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro k _
  have p := zero_lt_one.trans_le (one_le k 0)
  split
  · nlinarith only [mul_nonneg p.le (sq_nonneg ‖a k‖)]
  · rename_i hi
    nlinarith only [mul_le_mul_of_nonneg_right (le.trans (le_of_not_gt hi)) (sq_nonneg ‖a k‖)]


variable {i o : CurvedFace}
    (oi : i.Outward (core i.R i.z)) (oo : o.Outward (core o.R o.z))
    (axis : circle 0 ∈ core i.R i.z)
    (ci : IsCompact (closure (core i.R i.z))) (co : IsCompact (closure (core o.R o.z)))
    (nest : closure (core i.R i.z) ⊆ core o.R o.z)

include oi oo axis ci co nest in
/-- The unshifted pressure pairing controls a positive half derivative modulo
a fixed finite band. No constant depends on the Fourier truncations. -/
theorem trace_garding :
    ∃ C N : ℝ, 0 < C ∧ 0 < N ∧ ∀ (S T : Finset FaceMode) (a b : FaceMode → ℂ)
      (h k : Label) (v : ShapeDerivative i o h k),
      (∀ q, facePoly S a q = (h q : ℂ)) → (∀ q, facePoly T b q = (k q : ℂ)) →
      modeMass S a + modeMass T b ≤
        C * (-v.pairing h k) + N * (lowMass N S a + lowMass N T b) := by
  obtain ⟨C,pC,est⟩ := polynomial_coercivity i o oi oo axis ci co nest
  obtain ⟨A,pA,ea⟩ := shift_bound i
  obtain ⟨B,pB,eb⟩ := shift_bound o
  let N := 2*C*(A+B)+1
  have la : 2*C*A ≤ N := by unfold N; nlinarith
  have lb : 2*C*B ≤ N := by unfold N; nlinarith
  refine ⟨2*C,N,by positivity,by unfold N; positivity,?_⟩
  intro S T a b h k v ha hb
  have e := est S T a b h k v ha hb
  have ea' := (mul_le_mul_of_nonneg_left (ea S a h ha) pC.le).trans (absorb_shift la S a)
  have eb' := (mul_le_mul_of_nonneg_left (eb T b k hb) pC.le).trans (absorb_shift lb T b)
  have lo (s : Finset FaceMode) (u : FaceMode → ℂ) : 0 ≤ lowMass N s u :=
    Finset.sum_nonneg fun _ _ => by split <;> positivity
  rw [v.pairing_energy v oi oo axis ci co nest]
  unfold totalEnergy at e
  linarith only [e,ea',eb',mul_le_mul_of_nonneg_right la (lo S a),
    mul_le_mul_of_nonneg_right lb (lo T b)]

private theorem real_trace {S : Finset FaceMode} {a : FaceMode → ℂ} {h : Label}
    (ha : ∀ q, facePoly S a q = (h q : ℂ)) : ContDiff ℝ 15 h ∧ Periodic h := by
  constructor
  · simpa only [ha,Complex.ofReal_re] using (facePoly_real_smooth S a (n := 15))
  · simpa only [ha,Complex.ofReal_re] using facePoly_real_periodic S a

include oi oo axis ci co nest in
/-- The physical quadratic form controls the half-order interface energy
modulo the same fixed band, without assuming any auxiliary shape response. -/
theorem ideal_garding :
    ∃ C N : ℝ, 0 < C ∧ 0 < N ∧ ∀ (S T : Finset FaceMode) (a b : FaceMode → ℂ)
      (h k : Label) (V W F G Z : Space → Space) (μ γ p q : ℝ),
      0 < μ → 0 ≤ γ → 0 ≤ p → 0 ≤ q → Displacement i o h k V W F G Z →
      (∀ q, facePoly S a q = (h q : ℂ)) → (∀ q, facePoly T b q = (k q : ℂ)) →
      modeMass S a + modeMass T b ≤
        C * (μ * quadratic i o h k V W F G Z μ γ p q) +
        N * (lowMass N S a + lowMass N T b) := by
  obtain ⟨C,N,pC,pN,test⟩ := trace_garding oi oo axis ci co nest
  refine ⟨C,N,pC,pN,?_⟩
  intro S T a b h k V W F G Z μ γ p q pm pg pp pq d ha hb
  obtain ⟨ch,ph⟩ := real_trace ha
  obtain ⟨ck,pk⟩ := real_trace hb
  obtain ⟨v⟩ := GraphMetric.harmonic_shape i o oi oo ci co nest ch ph ck pk
  have lb := mul_le_mul_of_nonneg_left (d.lower oi oo axis ci co nest v pm pg pp pq) pm.le
  rw [mul_inv_cancel_left₀ pm.ne'] at lb
  exact (test S T a b h k v ha hb).trans
    (add_le_add_left (mul_le_mul_of_nonneg_left lb pC.le) _)


private theorem band_cover (N : ℝ) :
    ∃ L : Finset FaceMode, ∀ k : FaceMode, R k 0 < N → k ∈ L := by
  obtain ⟨n,hn⟩ := exists_int_gt N
  refine ⟨(Finset.Icc (-n) n) ×ˢ (Finset.Icc (-n) n),?_⟩
  intro k hk
  simp only [R,Prod.fst_zero,Prod.snd_zero,Int.cast_zero,sub_zero] at hk
  have b₁ : |(k.1 : ℝ)| ≤ n := by linarith [abs_nonneg (k.2 : ℝ)]
  have b₂ : |(k.2 : ℝ)| ≤ n := by linarith [abs_nonneg (k.1 : ℝ)]
  rw [Finset.mem_product,Finset.mem_Icc,Finset.mem_Icc]
  exact_mod_cast And.intro (abs_le.mp b₁) (abs_le.mp b₂)

include oi oo axis ci co nest in
/-- A single finite band works for every pressure, permeability and pair of
finite spectra. Displacements with vanishing low modes have nonnegative energy. -/
theorem ideal_high :
    ∃ (C : ℝ) (L : Finset FaceMode), 0 < C ∧ ∀ (S T : Finset FaceMode) (a b : FaceMode → ℂ)
      (h k : Label) (V W F G Z : Space → Space) (μ γ p q : ℝ),
      0 < μ → 0 ≤ γ → 0 ≤ p → 0 ≤ q → Displacement i o h k V W F G Z →
      (∀ q, facePoly S a q = (h q : ℂ)) → (∀ q, facePoly T b q = (k q : ℂ)) →
      (∀ j ∈ S, j ∈ L → a j = 0) → (∀ j ∈ T, j ∈ L → b j = 0) →
      modeMass S a + modeMass T b ≤ C * (μ * quadratic i o h k V W F G Z μ γ p q) ∧
      0 ≤ quadratic i o h k V W F G Z μ γ p q := by
  obtain ⟨C,N,pC,_,test⟩ := ideal_garding oi oo axis ci co nest
  obtain ⟨L,inc⟩ := band_cover N
  have z {S : Finset FaceMode} {a : FaceMode → ℂ} (ha : ∀ j ∈ S, j ∈ L → a j = 0) :
      lowMass N S a = 0 := by
    apply Finset.sum_eq_zero
    intro j hj
    split
    · rename_i m
      simp [ha j hj (inc j m)]
    · rfl
  have nn (S : Finset FaceMode) (a : FaceMode → ℂ) : 0 ≤ modeMass S a :=
    Finset.sum_nonneg fun j _ => mul_nonneg (zero_le_one.trans (one_le j 0)) (sq_nonneg _)
  refine ⟨C,L,pC,?_⟩
  intro S T a b h k V W F G Z μ γ p q pm pg pp pq d ha hb za zb
  have e := test S T a b h k V W F G Z μ γ p q pm pg pp pq d ha hb
  rw [z za,z zb,add_zero,mul_zero,add_zero] at e
  exact ⟨e,nonneg_of_mul_nonneg_right (nonneg_of_mul_nonneg_right
    ((add_nonneg (nn S a) (nn T b)).trans e) pC) pm⟩

end Persist.LocalEnergy
end PlasmaLean.Circular.Construction.Flow
