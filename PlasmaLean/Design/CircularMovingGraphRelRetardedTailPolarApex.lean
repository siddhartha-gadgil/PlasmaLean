/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelRetardedTailPolar

/-! # Removal of the quadratic radial weight on the light cone -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Pulse.Retarded.Tail
open Fields MeasureTheory Set Filter Topology Metric Planar Column Sheet MaxwellGroup.Kirchhoff Lateral
open MaxwellGroup Flight Flight.Species RelJump
open Average (Spacetime)
open scoped ENNReal ContDiff RealInnerProductSpace

variable {t d B : ℝ} {F : Space × ℝ → ℝ}
abbrev coneTime (t : ℝ) := sphereLaw.prod (volume.restrict (Ioc 0 t))

def follow (x : Space) (t : ℝ) (u : Ray × ℝ) := (x+(t-u.2) • (u.1:Space),u.2)

theorem follow_cont (x : Space) (t : ℝ) : Continuous (follow x t) := by unfold follow; fun_prop

theorem apex (x : Space) (ht : 0 ≤ t) (hd : 0 < d) (pb : 0 ≤ B)
    (m : Measurable F) (h : ∀ z, F z ∈ Icc 0 B) :
    (∫ z, F (follow x t z) ∂coneTime t) ≤
      sphereLaw.real univ * (B*d) + discrepancy F (x,t)/d^2 := by
  have : IsFiniteMeasure (volume.restrict (ball x t)) :=
    isFiniteMeasure_restrict.mpr measure_ball_lt_top.ne
  have b (z) : ‖F z‖ ≤ B := (Real.norm_of_nonneg (h z).1).trans_le (h z).2
  have i : IntegrableOn (fun y => F (y,t-‖y-x‖)) (ball x t) :=
    Integrable.of_bound (m.comp (by fun_prop :
      Measurable (fun y => (y,t-‖y-x‖)))).aestronglyMeasurable B (ae_of_all _ fun _ => b _)
  let G := fun z => F (follow x t z)
  let W := fun z : Ray × ℝ => (t-z.2)^2 * G z
  let a := (Ioc (t-d) t).indicator (fun _ => B)
  have mg : Measurable G := m.comp (follow_cont x t).measurable
  have mi : Integrable G (coneTime t) :=
    Integrable.of_bound mg.aestronglyMeasurable B (ae_of_all _ fun _ => b _)
  have mw : Integrable W (coneTime t) := by
    refine Integrable.of_bound (by unfold W; fun_prop) (t^2*B) ?_
    filter_upwards [Measure.quasiMeasurePreserving_snd.ae (ae_restrict_mem measurableSet_Ioc)] with z hz
    unfold W
    rw [norm_mul,Real.norm_of_nonneg (sq_nonneg _)]
    exact mul_le_mul (pow_le_pow_left₀ (sub_nonneg.mpr hz.2)
      (sub_le_self t hz.1.le) 2) (b _) (norm_nonneg _) (sq_nonneg _)
  have ai : Integrable a :=
    (integrable_indicator_iff measurableSet_Ioc).mpr (integrableOn_const measure_Ioc_lt_top.ne)
  have ma : Integrable (fun z : Ray × ℝ => a z.2) (coneTime t) := ai.integrableOn.comp_snd sphereLaw
  have val : (∫ z, a z.2 ∂coneTime t) ≤ sphereLaw.real univ * (B*d) := by
    rw [integral_prod _ ma]
    dsimp only
    rw [integral_const,smul_eq_mul]
    apply mul_le_mul_of_nonneg_left _ measureReal_nonneg
    have p : ∀ᵐ s, 0 ≤ a s := ae_of_all _ fun _ => indicator_nonneg (fun _ _ => pb) _
    refine (integral_mono_measure Measure.restrict_le_self p ai).trans ?_
    unfold a
    rw [integral_indicator measurableSet_Ioc,setIntegral_const,Real.volume_real_Ioc_of_le
      (by linarith : t-d ≤ t),smul_eq_mul]
    exact le_of_eq (by ring)
  have wv : (∫ z, W z ∂coneTime t) = discrepancy F (x,t) := by
    rw [integral_prod _ mw, ← polar x ht i]
    simp_rw [intervalIntegral.integral_of_le ht]
    rfl
  have q : ∀ᵐ z ∂coneTime t, G z ≤ a z.2 + W z / d^2 := by
    filter_upwards [Measure.quasiMeasurePreserving_snd.ae (ae_restrict_mem measurableSet_Ioc)] with z hz
    have n : 0 ≤ G z := (h _).1
    by_cases l : t-d < z.2
    · unfold a
      rw [indicator_of_mem (show z.2 ∈ Ioc (t-d) t from ⟨l,hz.2⟩)]
      exact (h _).2.trans (le_add_of_nonneg_right (by unfold W; positivity))
    unfold a
    rw [indicator_of_notMem (show z.2 ∉ Ioc (t-d) t from fun e => l e.1),zero_add,
      le_div_iff₀ (by positivity : 0 < d^2),mul_comm]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hd.le (by linarith : d ≤ t-z.2) 2) n
  refine (integral_mono_ae mi (ma.add (mw.div_const _)) q).trans ?_
  simp only [Pi.add_apply]
  rw [integral_add ma (mw.div_const _),integral_div,wv]
  exact add_le_add val le_rfl

end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Pulse.Retarded.Tail
