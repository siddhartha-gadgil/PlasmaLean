/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialStabilityPeakWeighted
public import TauCeti.MeasureTheory.Measure.Hausdorff

/-! # Moving observations with the radial factor removed -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Pulse.Retarded.Timelike
open Fields MeasureTheory Set Filter Topology Metric Planar Column Sheet MaxwellGroup.Kirchhoff Lateral
open MaxwellGroup Flight Flight.Species RelJump
open Average (Spacetime)
open Tail
open scoped NNReal ENNReal ContDiff RealInnerProductSpace

variable {v : ℝ≥0} {γ : ℝ → Space} {t T B d : ℝ} {F : Space × ℝ → ℝ}


/-- A lateral integral without the quadratic radial weight. -/
def lateral (F : Space × ℝ → ℝ) (z : Space × ℝ) :=
  ∫ w, F (follow z.1 z.2 w) ∂coneTime z.2

theorem lateral_meas (m : Measurable F) : Measurable (lateral F) := by
  let S := {y : (Space × ℝ) × Ray × ℝ | 0 < y.2.2 ∧ y.2.2 ≤ y.1.2}
  let G := S.indicator (fun z => F (follow z.1.1 z.1.2 z.2))
  have i : Measurable (fun z : (Space × ℝ) × Ray × ℝ => z.2.2) := by fun_prop
  have j : Measurable (fun z : (Space × ℝ) × Ray × ℝ => z.1.2) := by fun_prop
  have ms : MeasurableSet S := (measurableSet_lt (measurable_const (a:=(0:ℝ))) i).inter
    (measurableSet_le i j)
  have mg : Measurable G := (m.comp
    (show Measurable (fun z : (Space × ℝ) × Ray × ℝ => follow z.1.1 z.1.2 z.2)
      by unfold follow; fun_prop)).indicator ms
  have e (z : Space × ℝ) : lateral F z =
      ∫ w, G (z,w) ∂sphereLaw.prod (volume : Measure ℝ) := by
    have u := Measure.prod_restrict (μ:=sphereLaw) (ν:=volume) univ (Ioc (0:ℝ) z.2)
    rw [Measure.restrict_univ] at u
    rw [lateral,coneTime,u,← integral_indicator (MeasurableSet.univ.prod measurableSet_Ioc)]
    apply integral_congr_ae
    filter_upwards with w
    simp only [G,S,indicator,mem_prod,mem_univ,true_and,mem_ofPred_eq,mem_Ioc]
  rw [funext e]
  exact (StronglyMeasurable.integral_prod_right
    (f:=fun z w => G (z,w)) mg.stronglyMeasurable).measurable

theorem lateral_nonneg (h : ∀ z, F z ∈ Icc 0 B) (z : Space × ℝ) :
    0 ≤ lateral F z := integral_nonneg fun _ => (h _).1

theorem lateral_bound (h : ∀ z, F z ∈ Icc 0 B) (x : Space) (ht : t ∈ Ioc (0:ℝ) T) :
    ‖lateral F (x,t)‖ ≤ sphereLaw.real univ * T * B := by
  rw [Real.norm_of_nonneg (lateral_nonneg h _)]
  refine (integral_mono_of_nonneg (ae_of_all _ fun _ => (h _).1)
    (integrable_const B) (ae_of_all _ fun _ => (h _).2)).trans ?_
  rw [integral_const,smul_eq_mul]
  have eq : (coneTime t).real univ = sphereLaw.real univ * t := by
    rw [measureReal_def,coneTime,← univ_prod_univ,Measure.prod_prod,ENNReal.toReal_mul,
      Measure.restrict_apply_univ]
    rw [← measureReal_def,← measureReal_def,Real.volume_real_Ioc_of_le ht.1.le,sub_zero]
  rw [eq]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ht.2 measureReal_nonneg)
    ((h (0,0)).1.trans (h _).2)

def traceCost (v : ℝ≥0) (T B d M : ℝ) :=
  T*(sphereLaw.real univ*(B*d)) + ((1-(v:ℝ))⁻¹*M)/d^2

theorem lateral_cost (a : LipschitzWith v γ) (p : v < 1) (m : Measurable F)
    (h : ∀ z, F z ∈ Icc 0 B) {U : Set Space} (fin : volume U ≠ ⊤)
    (inside : ∀ t ∈ Ioc (0:ℝ) T, ball (γ t) t ⊆ U)
    (pt : 0 ≤ T) (pd : 0 < d) :
    (∫ t in Ioc (0:ℝ) T, lateral F (γ t,t)) ≤
      traceCost v T B d (∫ x in U, ∫ s in Ioc (0:ℝ) T, F (x,s)) := by
  obtain ⟨i,j⟩ := weighted a p m h fin inside
  have pb := (h (0,0)).1.trans (h _).2
  let A := sphereLaw.real univ*(B*d)
  have k : IntegrableOn (fun _ => A) (Ioc (0:ℝ) T) := integrableOn_const measure_Ioc_lt_top.ne
  have g := i.div_const (d^2)
  refine (integral_mono_of_nonneg (ae_of_all _ fun _ => lateral_nonneg h _) (k.add g) ?_).trans ?_
  · filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    exact apex (γ t) ht.1.le pd pb m h
  rw [integral_add' k g,setIntegral_const,Real.volume_real_Ioc_of_le pt,
    smul_eq_mul,sub_zero,integral_div]
  exact add_le_add le_rfl (div_le_div_of_nonneg_right j (sq_nonneg _))

end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Pulse.Retarded.Timelike
