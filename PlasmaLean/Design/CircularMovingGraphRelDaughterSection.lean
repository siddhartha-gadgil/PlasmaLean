/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import TauCeti.MeasureTheory.Function.Jacobian
public import PlasmaLean.Design.CircularMovingGraphRelLocalLimitSquare
public import PlasmaLean.Design.CircularMovingGraphRelCollisionJacobian

/-! # Boosted product Jacobians on individual centre slices -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel

open MeasureTheory Set PlasmaLean.Contract
open scoped NNReal

open Fields Real
open scoped RealInnerProductSpace

namespace Kernel

open Filter Topology Metric
open scoped ContDiff

namespace Local

open Collision

/-- At fixed centre momentum and emission direction only the total
laboratory momentum varies. -/
def sectionMap (out : Space × Space → Direction → Space) (l : Space) (d : Direction)
    (P : Space) := out (toLab (P,l)) d

/-- Regularity of the *whole* section containing any active pair.
One accepted event controls the derivative at all points of the total momentum ball. -/
structure Channel (out : Space × Space → Direction → Space) : Prop where
  continuous : Continuous (Function.uncurry out)
  regular : ∀ {c : ℝ} {P l : Space}, accepted c (toLab (P,l)) ≠ 0 →
    ∀ d : Direction, RegularProduct (sectionMap out l d) P (sectionMap out l d P)

/-- Fixing the centre variable makes the invariant mass constant in both channels. -/
theorem sections_eq {P l : Space} {i : Incident} (e : toLab (P,l) = (i.pD,i.pT))
    (d : Direction) :
    sectionMap alpha l d = daughter i.W (h i.W) (i.w d) ∧
    sectionMap neutron l d = daughter i.W (i.W - h i.W) (-i.w d) := by
  have a : centerFrame (P,l) = i.frame := by
    rw [← i.coordinates,← e,toCenter_toLab]
  have b : Collision.H D l + Collision.H T (-l) = i.W := congrArg Frame.W a
  constructor
  · funext X
    unfold sectionMap alpha
    simp only [boosted_frame,← Frame.daughter_eq]
    change daughter (Collision.H D l + Collision.H T (-l)) (h (Collision.H D l + Collision.H T (-l)))
      (kstar (Collision.H D l + Collision.H T (-l)) • (d : Space)) X = _
    rw [b]
    rfl
  · funext X
    unfold sectionMap neutron
    simp only [boosted_frame,← Frame.daughter_eq]
    change daughter (Collision.H D l + Collision.H T (-l)) (Collision.H D l + Collision.H T (-l) - h (Collision.H D l + Collision.H T (-l)))
      (-(kstar (Collision.H D l + Collision.H T (-l)) • (d : Space))) X = _
    rw [b]
    rfl

/-- The actual two-body kernels satisfy the same uniform lower Jacobian estimate. -/
theorem channels : Channel alpha ∧ Channel neutron := by
  have both {c : ℝ} {P l : Space} (nz : accepted c (toLab (P,l)) ≠ 0) (d : Direction) :
      RegularProduct (sectionMap alpha l d) P (sectionMap alpha l d P) ∧
      RegularProduct (sectionMap neutron l d) P (sectionMap neutron l d P) := by
    obtain ⟨i,a,e⟩ := accepted_incident nz
    have p : P = i.P := (boosted_totals (P,l)).1.symm.trans
      (congrArg (fun x : Space × Space => x.1+x.2) e)
    obtain ⟨ld,ln⟩ := sections_eq e d
    obtain ⟨ad,an⟩ := i.products_regular a (mem_sphere_zero_iff_norm.mp d.property)
    rw [ld,ln,p,ad.value,an.value]
    exact ⟨ad,an⟩
  exact ⟨⟨products_continuous.1,fun a d => (both a d).1⟩,
    ⟨products_continuous.2,fun a d => (both a d).2⟩⟩

variable {out : Space × Space → Direction → Space} {c : ℝ}

/-- The three-dimensional change of variables along a slice has bounded
compression, measured against any measurable laboratory target. -/
theorem Channel.section_bound (o : Channel out) (c : ℝ) (l : Space) (d : Direction)
    {s : Set Space} (ms : MeasurableSet s) :
    volume {P | sectionMap out l d P ∈ s ∧ accepted c (toLab (P,l)) ≠ 0} ≤
      (ENNReal.ofReal ((0.1985:ℝ)^3))⁻¹ * volume s := by
  by_cases h : ∃ P, accepted c (toLab (P,l)) ≠ 0
  · obtain ⟨p,hp⟩ := h
    have a := o.regular hp d
    have b := map_restrict_le_smul_restrict_of_differentiableOn
      (f := sectionMap out l d) (t := univ) (s := ball 0 62000) volume isOpen_ball
      (a.smooth.differentiable (by simp)).differentiableOn
      (a.unique.mono fun _ h => (mem_ball_zero_iff.mp h).le)
      (mapsTo_univ _ _) (by norm_num : (0:ℝ) < 0.1985^3)
      (fun x hx => a.jacobian x (mem_ball_zero_iff.mp hx))
    specialize b s
    rw [Measure.map_apply a.smooth.continuous.measurable ms,
      Measure.restrict_apply (ms.preimage a.smooth.continuous.measurable),
      Measure.restrict_univ,smul_apply,smul_eq_mul] at b
    refine le_trans ?_ b
    exact measure_mono fun _ h => ⟨h.1,mem_ball_zero_iff.mpr (o.regular h.2 d).interior⟩
  · push Not at h
    simp [h]

end Local

end Kernel

end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel
