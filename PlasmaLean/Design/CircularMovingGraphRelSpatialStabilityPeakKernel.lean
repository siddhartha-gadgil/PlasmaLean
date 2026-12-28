/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialStabilityPeakCone
public import TauCeti.MeasureTheory.Measure.Hausdorff

/-! # Uniformity in the regularization kernel along subluminal paths -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Pulse.Retarded.Timelike
open Fields MeasureTheory Set Filter Topology Metric Planar Column Sheet MaxwellGroup.Kirchhoff Lateral
open MaxwellGroup Flight Flight.Species RelJump
open Average (Spacetime)
open Tail
open scoped NNReal ENNReal ContDiff RealInnerProductSpace

variable {v : ℝ≥0} {γ : ℝ → Space} {t T B d : ℝ} {F : Space × ℝ → ℝ}


variable {K : Space → ℝ} {U : Set Space}

def filtered (K : Space → ℝ) (F : Space × ℝ → ℝ) (x : Space) (t : ℝ) :=
  ∫ z : Space, |K z| * lateral F (x+z,t)

theorem filtered_int (a : LipschitzWith v γ) (m : Measurable F)
    (h : ∀ z, F z ∈ Icc 0 B) (ki : Integrable K) :
    Integrable (Function.uncurry (fun t z => |K z| * lateral F (γ t+z,t)))
      ((volume.restrict (Ioc (0:ℝ) T)).prod volume) := by
  have c := a.continuous
  have g : Measurable (fun z : ℝ × Space => lateral F (γ z.1+z.2,z.1)) :=
    (lateral_meas m).comp (show Measurable (fun z : ℝ × Space => (γ z.1+z.2,z.1)) by fun_prop)
  have i := ki.abs.comp_snd (volume.restrict (Ioc (0:ℝ) T))
  refine (i.mul_const (sphereLaw.real univ*T*B)).mono'
    (i.aestronglyMeasurable.mul g.aestronglyMeasurable) ?_
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Ioc)]
    with z hz
  change ‖|K z.2| * lateral F (γ z.1+z.2,z.1)‖ ≤ _
  rw [norm_mul,Real.norm_eq_abs,abs_abs]
  exact mul_le_mul_of_nonneg_left (lateral_bound h _ hz) (abs_nonneg _)

theorem filtered_cost (a : LipschitzWith v γ) (p : v < 1) (m : Measurable F)
    (h : ∀ z, F z ∈ Icc 0 B) (ki : Integrable K) (km : (∫ z, |K z|) = 1)
    (fin : volume U ≠ ⊤)
    (inside : ∀ z, K z ≠ 0 → ∀ t ∈ Ioc (0:ℝ) T, ball (γ t+z) t ⊆ U)
    (pt : 0 ≤ T) (pd : 0 < d) :
    IntegrableOn (fun t => filtered K F (γ t) t) (Ioc (0:ℝ) T) ∧
    (∫ t in Ioc (0:ℝ) T, filtered K F (γ t) t) ≤
      traceCost v T B d (∫ x in U, ∫ s in Ioc (0:ℝ) T, F (x,s)) := by
  let C := traceCost v T B d (∫ x in U, ∫ s in Ioc (0:ℝ) T, F (x,s))
  have i := filtered_int (T:=T) a m h ki
  refine ⟨i.integral_prod_left,?_⟩
  unfold filtered
  rw [integral_integral_swap i]
  refine (integral_mono_ae i.integral_prod_right (ki.abs.mul_const C) ?_).trans_eq ?_
  · filter_upwards with z
    change (∫ t in Ioc (0:ℝ) T, |K z| * lateral F (γ t+z,t)) ≤ |K z| * C
    rw [integral_const_mul]
    by_cases j : K z = 0
    · rw [j,abs_zero,zero_mul,zero_mul]
    have b : LipschitzWith v (fun t => γ t+z) :=
      LipschitzWith.of_dist_le_mul fun t s => by simpa only [dist_add_right] using a.dist_le_mul t s
    exact mul_le_mul_of_nonneg_left (lateral_cost b p m h fin (inside z j) pt pd) (abs_nonneg _)
  rw [integral_mul_const,km,one_mul]

end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Pulse.Retarded.Timelike
