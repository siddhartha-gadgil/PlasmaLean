/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphWallFinitePotential
public import PlasmaLean.Design.CircularMovingGraphWallFiniteEulerTotal

/-! # Independent physical energy bounds for the two interfaces and both densities -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow
open Set Filter Topology Fields MeasureTheory Real
open PolynomialField Vacuum Design.RationalStellarator Real Rotation
open Harmonic Axis Control Forms Contract CircleEquation
open PlasmaLean.Circular.CoilControl.Newton

namespace Persist
open Metric

open PhaseData
open CoilControl CoilControl.SmoothBoundary
open Fields.QSRank
open scoped RealInnerProductSpace
namespace GraphMetric

open CurvedFace Frequency
open scoped ContDiff

namespace WallPath
namespace Nonlinear

variable {i o : CurvedFace} {Ψ : Space ≃ₜ Space}
    {U J D K W : Set Space} {l μ p q b C : ℝ} {j : Jet K 0}
    {A M G F : Map3} {H : Space → Space}
    {v : TraceVacuum l j A M G F} (u : WallData v H μ p q b i o U J D W Ψ C)
variable {V X Y Z : Space → Space} {f g : Label}

variable {γ h L : ℝ}

variable {T S Φ : Space ≃ₜ Space}

open FiniteLift

def shape (i o : CurvedFace) (f g : Label) (C : ℝ) :=
  (i.loadHalf f + o.loadHalf g)/C/4 + (weightedRow i f f + weightedRow o g g)/2

def TrialBound (v : TraceVacuum l j A M G F) (H V : Space → Space)
    (μ p q : ℝ) (W : Set Space) (f g : Label) (i o : CurvedFace) (C : ℝ) : Prop :=
  ∀ γ > (1:ℝ), ∀ r : Trial v W γ,
    0 ≤ r.field H V ∧ 0 ≤ r.internal V μ p q ∧
    i.loadHalf f + o.loadHalf g ≤ C * r.field H V ∧
    r.field H V / 4 + (weightedRow i f f + weightedRow o g g)/2 +
      r.internal V μ p q ≤ r.changeEnergy H V μ p q

include u

theorem physical_bound (w : Motion i o Ψ W f g V Φ)
    (r : TrialBound v H V μ p q W f g i o C) (pm : 0 ≤ μ) (pp : 0 ≤ p) (pq : 0 ≤ q)
    (a : MaterialPath (core v.R v.z) T)
    (d : MaterialPath (core v.S v.w \ core v.R v.z) S)
    (y : Allowed (W \ core v.S v.w) Φ (H+v.correction.Y) Y) (pg : 1 < γ) :
    let E := potential v W μ p q γ Φ (T.trans Φ) (S.trans Φ) Y - base v H W μ p q γ
    shape i o f g C ≤ E ∧
    μ * min p q * densityError v T S Φ ^ 2 ≤ 2 * volume.real W * (E - shape i o f g C) := by
  intro E
  obtain ⟨Z,z,eq⟩ := realized u w a d y
  let t := Trial.advected u a d z γ
  obtain ⟨_,n,k,l⟩ := r γ pg t
  have h : (i.loadHalf f + o.loadHalf g)/C ≤ t.field H V :=
    (div_le_iff₀ u.pos).mpr (by rw [mul_comm]; exact k)
  have e : t.changeEnergy H V μ p q = E := eq γ
  have j : t.internal V μ p q ≤ E - shape i o f g C := by
    unfold shape
    linarith only [h,e,l]
  exact ⟨by linarith only [j,n],(Trial.advected_density u a d z pg w pm pp pq).trans
    (mul_le_mul_of_nonneg_left j (by positivity))⟩

end Nonlinear
end WallPath
end GraphMetric
end Persist
end PlasmaLean.Circular.Construction.Flow
