/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphWallFiniteReviewInterpolation
public import PlasmaLean.Design.CircularMovingGraphWallFiniteAuditMinimum

/-! # Equality at the fourth-moment threshold -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow
open Set Filter Topology Fields MeasureTheory Real
open scoped Interval
open PolynomialField Vacuum Design.RationalStellarator Real Rotation
open Harmonic Axis Control Forms Contract CircleEquation
open PlasmaLean.Circular.CoilControl.Newton

namespace Persist.GraphMetric
open Metric PhaseData CoilControl CoilControl.SmoothBoundary
open Fields.QSRank
open scoped RealInnerProductSpace ContDiff
open CurvedFace Frequency
namespace WallPath.Nonlinear

namespace Audit
open FiniteLift WallVacuum

namespace Custom

variable {i o : CurvedFace} {Ψ : Space ≃ₜ Space}
    {U J D K W : Set Space} {l μ p q b C : ℝ} {j : Jet K 0}
    {A M G F : Map3} {H : Space → Space}
    {v : TraceVacuum l j A M G F} (u : WallData v H μ p q b i o U J D W Ψ C)
variable {V X Y Z : Space → Space} {f g : Label}

variable {γ h L : ℝ}

variable {T S Φ : Space ≃ₜ Space}

/-- If the weighted half derivative of a regular height vanishes,
then the entire continuous height vanishes, including its constant mode. -/
theorem trace_zero (cf : Fourth f) (h : i.loadHalf f ≤ 0) : f = 0 := by
  obtain ⟨k,_,t⟩ := interpolate_fourth i
  have e := le_antisymm h (i.loadHalf_nonneg f)
  have a := t f cf
  rw [e,mul_zero] at a
  have z : size 1 f ≤ 0 := by
    by_contra! pos
    exact (not_lt.mpr a) (pow_pos pos _)
  funext x
  exact norm_le_zero_iff.mp ((cf.value x).trans z)

theorem rigid (u : WallData v H μ p q b i o U J D W Ψ C)
    (pm : 0 < μ) (pp : 0 < p) (qq : 0 < q)
    (hf : Fourth f) (hg : Fourth g)
    (w : Motion i o Ψ W f g V Φ) (z : f = 0 → g = 0 → V = 0)
    (hb : TrialBound v H V μ p q W f g i o C)
    (r : Trial v W γ) (pg : 1 < γ) (e : r.changeEnergy H V μ p q ≤ 0) :
    Unchanged r f g V Φ := by
  obtain ⟨n,t,h,b⟩ := hb γ pg r
  have a := add_nonneg (weightedRow_nonneg i f) (weightedRow_nonneg o g)
  have m : r.field H V ≤ 0 := by linarith only [a,t,b,e]
  have k : r.internal V μ p q ≤ 0 := by linarith only [a,n,b,e]
  have l := h.trans (mul_nonpos_of_nonneg_of_nonpos u.pos.le m)
  have fz := trace_zero hf ((le_add_of_nonneg_right (o.loadHalf_nonneg g)).trans l)
  have gz := trace_zero hg ((le_add_of_nonneg_left (i.loadHalf_nonneg f)).trans l)
  have vz := z fz gz
  have ez : Φ = Homeomorph.refl _ := by
    ext1 x
    simp only [w.map.chart,vz,Pi.zero_apply,add_zero,Homeomorph.refl_apply,id_eq]
  rw [fz,gz,vz,ez]
  rw [vz] at m k
  exact rest u pm pp qq r pg m k

end Custom
end Audit
end WallPath.Nonlinear
end Persist.GraphMetric
end PlasmaLean.Circular.Construction.Flow
