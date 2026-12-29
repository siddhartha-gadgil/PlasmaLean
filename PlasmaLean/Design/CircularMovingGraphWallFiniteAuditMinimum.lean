/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphWallFiniteAuditSmall
public import PlasmaLean.Design.CircularMovingGraphWallFiniteAuditPhysical

/-! # A strict energy minimum and sharp density bound for a prescribed linear lift -/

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

variable {i o : CurvedFace} {Ψ : Space ≃ₜ Space}
    {U J D K W : Set Space} {l μ p q b C : ℝ} {j : Jet K 0}
    {A M G F : Map3} {H : Space → Space}
    {v : TraceVacuum l j A M G F} (u : WallData v H μ p q b i o U J D W Ψ C)
variable {V X Y Z : Space → Space} {f g : Label}

variable {γ h L : ℝ}

variable {T S Φ : Space ≃ₜ Space}

open Reduced

/-- One chart, chosen via the given Euclidean collars, for all exponents, fields and
plasma masses. The minimum is strict modulo null-set changes of the data. -/
def Prescribed (v : TraceVacuum l j A M G F) (H : Space → Space) (μ p q : ℝ)
    (i o : CurvedFace) (Ψ : Space ≃ₜ Space) (W : Set Space) (C : ℝ)
    (t : Collars Ψ i o W) : Prop :=
  ∀ ε > (0:ℝ), ∃ δ > (0:ℝ), ∀ f g : Label, FiniteLift.Regular f → FiniteLift.Regular g →
    distance f g ≤ δ →
    let V := t.lift (f,g)
    ∃ Φ, Motion i o Ψ W f g V Φ ∧ Size V 1 ∧ Size V ε ∧ Size V (1/4) ∧
      TrialBound v H V μ p q W f g i o C ∧
      Sharp v H V μ p q W f g i o C Φ ∧
      ∀ γ > (1:ℝ), ∀ r : Trial v W γ,
        r.changeEnergy H V μ p q = 0 ↔ Unchanged r f g V Φ

/-- The collar choice precedes even the prescribed upper bound on the chart size. -/
def Minimum (v : TraceVacuum l j A M G F) (H : Space → Space) (μ p q : ℝ)
    (i o : CurvedFace) (Ψ : Space ≃ₜ Space) (W : Set Space) (C : ℝ) : Prop :=
  ∃ t : Collars Ψ i o W, Prescribed v H μ p q i o Ψ W C t

/-- Each admissible choice of the two supporting bands and cutoffs works. -/
theorem prescribed (u : WallData v H μ p q b i o U J D W Ψ C)
    (pm : 0 < μ) (pq : q < p) (qq : 0 < q) (t : Collars Ψ i o W) :
    Prescribed v H μ p q i o Ψ W C t := by
  intro ε pe
  obtain ⟨δ,pd,small⟩ := t.trial u pm.le (qq.trans pq).le qq.le
    (lt_min pe (by norm_num : (0:ℝ) < 1/4))
  refine ⟨δ,pd,fun f g hf hg hs => ?_⟩
  obtain ⟨Φ,w,one,sz,hb⟩ := small f g hf hg hs
  have bound {r : ℝ} (hr : min ε (1/4) ≤ r) : Size (t.lift (f,g)) r :=
    fun x => ⟨(sz x).1.trans hr,(sz x).2.trans hr⟩
  refine ⟨Φ,w,one,bound (min_le_left _ _),bound (min_le_right _ _),hb,
    sharp u pm.le pq.le qq.le w hb,fun γ pg r => ?_⟩
  have z : f = 0 → g = 0 → t.lift (f,g) = 0 := by
    rintro rfl rfl
    exact map_zero t.lift
  exact ⟨fun e => rigid u pm (qq.trans pq) qq hf hg w z hb r pg e.le,
    fun a => a.attains H μ p q⟩

/-- Fixing two collars supplies the asserted simultaneous minimum. -/
theorem minimum (u : WallData v H μ p q b i o U J D W Ψ C)
    (pm : 0 < μ) (pq : q < p) (qq : 0 < q) : Minimum v H μ p q i o Ψ W C := by
  obtain ⟨t⟩ := collars u
  exact ⟨t,prescribed u pm pq qq t⟩

end Audit
end WallPath.Nonlinear
end Persist.GraphMetric
end PlasmaLean.Circular.Construction.Flow
