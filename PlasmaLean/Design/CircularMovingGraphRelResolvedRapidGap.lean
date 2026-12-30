/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedRapidSensor
public import PlasmaLean.Design.CircularMovingGraphRelResolvedRapidBand

/-! # Localizing a rapid detector on the spatial strip -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
open Fields MeasureTheory Set Filter Topology Metric
open Bath.Burn Bath.Burn.Rel
open scoped NNReal ENNReal ContDiff RealInnerProductSpace
open Layer Flight.Species Kernel
namespace Matched.Resolved

open Rel.Mild Mild.Pulse Spatial Cuts MaxwellGroup
open scoped Classical Interval
namespace Orbit
open Gross.Tree.Kinetic
open Bath.Burn.Retain

open Gross Gross.Tree Transition
open Rel.Mild.Column.Change Rel.Mild.Column.Change.Harmonic
namespace Magnetic.Rapid

variable {W D U : Set Space} {y : SI.System W} {i : Fin 4}
    {B : Space → Space} {k : Collar B} {ℓ r P V t L : ℝ} {s : Phase}

variable {m : Mask k} {C : ℝ}

theorem Band.near (u : Band k i C P ℓ t r) :
    k.strip (3*r) ⊆ k.strip (k.δ/2) :=
  fun _ a => ⟨a.1, a.2.trans (by linarith [u.small,u.positive])⟩

theorem shift_le (b : Bounds m C) (u : Band k i C P ℓ t r)
    (a : ℓ⁻¹ • s.2.1 ∈ k.Ω) (p : ‖s.2.2‖ ≤ P) :
    |weight i t s.2.2 * ⟪s.2.2,vector m ℓ s.2.1⟫| ≤ r := by
  have l : 0 < ℓ := one_pos.trans_le u.length
  have q : 0 < t := one_pos.trans_le u.rate
  have := b.positive
  have := light_pos
  have y := weight_nonneg i q s.2.2
  rw [abs_mul,abs_of_nonneg y]
  refine (mul_le_mul (weight_le i q _)
    ((abs_real_inner_le_norm _ _).trans
      (mul_le_mul_of_nonneg_left (b.vector_cap l a) (norm_nonneg _)))
    (abs_nonneg _) (by positivity)).trans ?_
  refine le_trans ?_ u.gap
  unfold displacement
  calc
    _ = SI.light * ‖s.2.2‖^3 * C / (t * ℓ) := by ring
    _ ≤ _ := by gcongr

theorem at_zero (b : Bounds m C) (u : Band k i C P ℓ t r)
    (a : k.Zero (ℓ⁻¹ • s.2.1)) (p : ‖s.2.2‖ ≤ P) :
    (sensor m ℓ i t y).1 s ≤ r^2 := by
  have d : ℓ⁻¹ • s.2.1 ∈ k.strip (k.δ/2) :=
    ⟨subset_closure a.1, by rw [a.2,abs_zero]; linarith [k.positive]⟩
  rw [sensor_eq,value,height,(m.on _ d).self_of_nhds,a.2,one_mul,zero_add,sub_self,
    mul_zero,zero_pow (by norm_num),add_zero]
  exact sq_le_sq' (abs_le.mp (shift_le b u a.1 p)).1 (abs_le.mp (shift_le b u a.1 p)).2

theorem inside (b : Bounds m C) (u : Band k i C P ℓ t r)
    (e : (sensor m ℓ i t y).1 s ≤ (2*r)^2) (p : s ∈ zoneCap k ℓ P) :
    ℓ⁻¹ • s.2.1 ∈ k.strip (3*r) ∧ |(test m ℓ i t y).1 s| ≤ 2*r := by
  have l := u.positive
  rw [sensor_eq] at e
  have f := abs_le.mpr (abs_le_of_sq_le_sq'
    ((le_add_of_nonneg_right (sq_nonneg _)).trans e) (by positivity))
  have a := (abs_le_of_sq_le_sq' ((le_add_of_nonneg_left (sq_nonneg _)).trans e)
    (by positivity)).2
  have w : 2/3 < m.η (ℓ⁻¹ • s.2.1) := by
    by_contra! h
    linarith only [mul_le_mul_of_nonneg_left h k.positive.le,a,u.small,l]
  have j : ℓ⁻¹ • s.2.1 ∈ k.Ω := by
    by_contra h
    rw [(m.off _ h).self_of_nhds] at w
    norm_num at w
  refine ⟨⟨subset_closure j,?_⟩,f⟩
  rw [value,height] at f
  have h := (abs_sub_abs_le_abs_add _ _).trans f
  have d := shift_le (s:=s) b u j (p j)
  rw [abs_mul,abs_of_pos (by linarith only [w] : 0 < m.η (ℓ⁻¹ • s.2.1))] at h
  have v : ℓ⁻¹ • s.2.1 ∈ k.strip (k.δ/2) := by
    refine ⟨subset_closure j,?_⟩
    linarith only [h,d,l,u.small,mul_le_mul_of_nonneg_right w.le
      (abs_nonneg (k.h (ℓ⁻¹ • s.2.1)))]
  rw [(m.on _ v).self_of_nhds,one_mul] at h
  linarith only [h,d]

end Magnetic.Rapid
end Orbit
end Matched.Resolved
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
