/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphConePhaseGrowth

/-! # Weighted phase inequalities and the planar comparison -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Cone
open Fields MeasureTheory Set Filter Topology Real
open scoped RealInnerProductSpace ContDiff

/-- The local variation estimate (M9) and scalar tests of (M20) after
testing in space with the tangent weight. H includes the additive source
on the singular branch. No bound outside the causal interval is needed. -/
def PhaseLaw (T C M : ℝ) (a d : Box) (b : ℝ → ℝ) : Prop :=
  ∃ H : ℝ → ℝ → ℝ,
    (∀ᵐ t ∂volume.restrict (Icc 0 T), IntegrableOn (H t) (Icc (-T) T) ∧
      (∀ᵐ z ∂volume.restrict (Icc (-T) T), 0 ≤ H t z) ∧
      (∫ z in Icc (-T) T, H t z) ≤ C*M*b t) ∧
    WeakMass T d.mass (fun t => C*d.mass t + C*(∫ z, H t z*a.column t z))

variable {T C M : ℝ} {a d : Box} {b : ℝ → ℝ}

theorem PhaseLaw.estimate (law : PhaseLaw T C M a d b) (pt : 0 ≤ T)
    (pc : 0 ≤ C) (pm : 0 ≤ M) (wa : a.Wedge T) (wd : d.Wedge T)
    (ib : IntegrableOn b (Icc 0 T)) (pb : ∀ᵐ t ∂volume.restrict (Icc 0 T), 1 ≤ b t) :
    ∀ᵐ t ∂volume.restrict (Icc 0 T),
      d.mass t ≤ exp (C*T)*(C^2*M)*accum (fun s => b s*a.peak s) t := by
  obtain ⟨H,localH,tests⟩ := law
  have mass := d.mass_integrable wd
  have peak := a.weighted_peak ib
  have pd (t) : 0 ≤ d.mass t := integral_nonneg (d.col_pos t)
  apply WeakMass.growth _ pt pc (by positivity) mass peak pd
    (pb.mono fun t p => mul_nonneg (zero_le_one.trans p) (a.peak_nonneg t))
  intro ψ c k p
  refine (tests ψ c k p).trans ?_
  have q : Continuous (fun s => ∫ t in s..T, ψ t) := by
    simp_rw [intervalIntegral.integral_symm T]
    exact (intervalIntegral.continuous_primitive
      (fun x y => c.continuous.intervalIntegrable x y) T).neg
  have i : IntegrableOn (fun s => C*d.mass s + C^2*M*(b s*a.peak s)) (Icc 0 T) :=
    (mass.const_mul _).add (peak.const_mul _)
  apply integral_mono_of_nonneg _ (i.mul_continuousOn q.continuousOn isCompact_Icc)
  · filter_upwards [localH,wa,ae_restrict_mem measurableSet_Icc] with s hs w time
    have cut : (∫ z, H s z*a.column s z) =
        ∫ z in Icc (-T) T, H s z*a.column s z := by
      rw [← integral_indicator measurableSet_Icc]
      apply integral_congr_ae
      filter_upwards [w] with z hz
      by_cases h : z ∈ Icc (-T) T
      · exact (indicator_of_mem h (fun z => H s z*a.column s z)).symm
      have big : s < |z| := time.2.trans_lt (lt_of_not_ge (mt abs_le.mp h))
      have eq : a.column s z = 0 := integral_eq_zero_of_ae
        ((hz big).mono fun _ b => by dsimp; rw [b,mul_zero])
      simp [indicator_of_notMem h,eq]
    have pos : 0 ≤ᵐ[volume.restrict (Icc (-T) T)] fun z => H s z*a.column s z :=
      hs.2.1.mono fun z h => mul_nonneg h (a.col_pos _ _)
    have up := integral_mono_of_nonneg pos (Integrable.mul_const hs.1 (a.peak s))
      ((hs.2.1.and (ae_restrict_of_ae (a.peak_upper s))).mono fun z h =>
        mul_le_mul_of_nonneg_left h.2 h.1)
    rw [integral_mul_const] at up
    have z := up.trans (mul_le_mul_of_nonneg_right hs.2.2 (a.peak_nonneg s))
    rw [cut]
    apply mul_le_mul_of_nonneg_right _ (intervalIntegral.integral_nonneg time.2 (fun t _ => p t))
    exact add_le_add_right ((mul_le_mul_of_nonneg_left z pc).trans_eq (by ring)) _
  filter_upwards [localH,wa,ae_restrict_mem measurableSet_Icc] with s hs w time
  apply mul_nonneg _ (intervalIntegral.integral_nonneg time.2 (fun t _ => p t))
  refine add_nonneg (mul_nonneg pc (pd _)) (mul_nonneg pc (integral_nonneg_of_ae ?_))
  filter_upwards [w,(ae_restrict_iff' measurableSet_Icc).mp hs.2.1] with z hz pz
  by_cases h : z ∈ Icc (-T) T
  · exact mul_nonneg (pz h) (a.col_pos _ _)
  have big : s < |z| := time.2.trans_lt (lt_of_not_ge (mt abs_le.mp h))
  have eq : a.column s z = 0 := integral_eq_zero_of_ae
    ((hz big).mono fun _ b => by dsimp; rw [b,mul_zero])
  simp [eq]

end PlasmaLean.Circular.Construction.Flow.Persist.Cone
