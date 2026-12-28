/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialConductionPlanarLaunch
public import PlasmaLean.Design.CircularMovingGraphRelColumnSolution

/-! # Lipschitz response to the planar Maxwell feedback -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
open Bath.Burn Bath.Burn.Rel Rel.Mild
open Fields MeasureTheory Set Filter Topology Metric Flight Flight.Species Real
open scoped RealInnerProductSpace Interval
namespace Conduction.PlanarResponse
open Planar.Line Rel.Average Rel.Collision

open Planar Planar.Kinetic
open scoped ContDiff
variable {m t T C e L : ℝ} {J : ℝ × ℝ → Space} {X Y : Space} {W : ℝ → Space}

/-- A global bound on the three physical components of a planar current. -/
structure CurrentBox (C : ℝ) (J : ℝ × ℝ → Space) : Prop where
  meas : Measurable J
  bound : ∀ z, ‖J z‖ ≤ C

theorem CurrentBox.pos (h : CurrentBox C J) : 0 ≤ C := (norm_nonneg _).trans (h.bound 0)

def currentCeiling (e C L : ℝ) :=
  ‖readE‖ * (C * ‖charges e‖ * Species.μ.real (Rel.Kernel.Local.Reaction.allSlots L))

theorem current_box {g : Fin 6 → ℝ × ℝ → Space → ℝ} (b : Kinetic.PhaseBox C g)
    (e L : ℝ) : CurrentBox (currentCeiling e C L) (Kinetic.current e L g) :=
  ⟨readE.continuous.measurable.comp (b.flow_meas e L),
    fun z => (readE.le_opNorm _).trans (mul_le_mul_of_nonneg_left (b.flow_bound e L z)
      (norm_nonneg _))⟩

theorem CurrentBox.ray (h : CurrentBox C J) (ht : 0 ≤ t) (x σ : ℝ) (i : Fin 3) :
    |Line.driven σ (fun y => J y i) (t,x)| ≤ C*t := by
  rw [← Real.norm_eq_abs,Line.driven,norm_neg]
  refine (norm_setIntegral_le_of_norm_le_const (by finiteness) (C:=C)
    (fun _ _ => (PiLp.norm_apply_le _ _).trans (h.bound _))).trans ?_
  rw [Real.volume_real_Ioc,sub_zero,max_eq_left ht]

private theorem norm_three {v : Space} {a : ℝ} (h : 0 ≤ a)
    (b : ∀ i, |v i| ≤ a) : ‖v‖ ≤ 2*a := by
  apply le_of_sq_le_sq _ (by positivity)
  rw [EuclideanSpace.norm_sq_eq,Fin.sum_univ_three]
  simp only [Real.norm_eq_abs]
  have p i := pow_le_pow_left₀ (abs_nonneg _) (b i) 2
  nlinarith [p 0,p 1,p 2,sq_nonneg a]

/-- The actual electric and magnetic self-fields in a bounded planar
column grow at most linearly at launch. This is pointwise even for a
merely measurable current, in the Duhamel representative. -/
theorem CurrentBox.fields (h : CurrentBox C J) (ht : 0 ≤ t) (x : ℝ) :
    ‖Line.electric 0 J (t,x)‖ ≤ 2*(C*t) ∧ ‖Line.magnetic 0 J (t,x)‖ ≤ 2*(C*t) := by
  have a := h.ray ht x 1 0
  have b := h.ray ht x (-1) 0
  have c := h.ray ht x 1 1
  have d := h.ray ht x (-1) 1
  have e := h.ray ht x 0 2
  obtain ⟨u,v,w,z,n,k⟩ := Line.driven_modes J (t,x)
  rw [← u,abs_le] at a
  rw [← v,abs_le] at b
  rw [← w,abs_le] at c
  rw [← z,abs_le] at d
  rw [← n,abs_le] at e
  have p := mul_nonneg h.pos ht
  constructor <;> refine norm_three p (fun i => ?_) <;> fin_cases i <;>
    simp only [Fin.isValue,Fin.reduceFinMk,abs_le] <;> constructor <;> linarith

theorem CurrentBox.meas_fields (h : CurrentBox C J) :
    Measurable (Line.electric 0 J) ∧ Measurable (Line.magnetic 0 J) := by
  have j (i : Fin 3) : Measurable (fun y => J y i) :=
    (PiLp.continuous_apply 2 _ _).measurable.comp h.meas
  have a := driven_meas 1 (j 0)
  have b := driven_meas (-1) (j 0)
  have c := driven_meas 1 (j 1)
  have d := driven_meas (-1) (j 1)
  have e := driven_meas 0 (j 2)
  have all (f : ℝ × ℝ → Space) (p : ∀ i, Measurable fun y => f y i) : Measurable f :=
    (WithLp.measurable_toLp 2 (Fin 3 → ℝ)).comp
      (show Measurable (fun y => (f y).ofLp) from measurable_pi_iff.mpr p)
  constructor <;> apply all <;> intro i <;>
    fin_cases i <;> simp [Line.electric,Line.magnetic,Line.normal,recoverE,recoverB,
      p₀,p₁,m₀,m₁,Line.mode] <;> fun_prop

end Conduction.PlanarResponse
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
