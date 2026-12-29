/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphWallFiniteEvolutionChange

/-! # Energy and mass estimates for any connected material histories -/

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

namespace Evolution

open Material WallVacuum

variable {i o : CurvedFace} {Ψ : Space ≃ₜ Space}
    {U J D K W : Set Space} {l μ p q b C : ℝ} {j : Jet K 0}
    {A M G F : Map3} {H : Space → Space}
    {v : TraceVacuum l j A M G F} (u : WallData v H μ p q b i o U J D W Ψ C)
variable {ρ σ γ t s : ℝ} {I : Set ℝ} {Y : Space → Space}

variable {m : Paths}

variable {V Z : Space → Space} {f g : Label} {T S Φ : Space ≃ₜ Space}

include u

theorem Chain.control (a : Chain.Compared (core v.R v.z) T)
    (d : Chain.Compared (core v.S v.w \ core v.R v.z) S)
    (w : Motion i o Ψ W f g V Φ) (bd : TrialBound v H V μ p q W f g i o C)
    (y : Allowed (W \ core v.S v.w) Φ (H+v.correction.Y) Y)
    (pm : 0 ≤ μ) (pp : 0 ≤ p) (pq : 0 ≤ q) (pg : 1 < γ) :
    Controls v i o W μ p q C f g (T.trans Φ) (S.trans Φ)
      (potential v W μ p q γ Φ (T.trans Φ) (S.trans Φ) Y - base v H W μ p q γ) := by
  obtain ⟨⟨δ,t⟩,e⟩ := a
  obtain ⟨⟨ε,s⟩,l⟩ := d
  obtain ⟨Z,z,h⟩ := (allowed_iff (outer_side u) w.map).mp y
  let r : Trial v W γ :=
    ⟨pushField T v.F - v.F,pushField S v.G - v.G,Z,density T,density S,
      t.preserved e (inner_side v) (MaterialPath.inner_noThrough v),
      s.preserved l (middle_side u) (MaterialPath.middle_noThrough u),
      z,t.mass (inner_side v) γ,s.mass (middle_side u) γ⟩
  obtain ⟨fn,hn,load,est⟩ := bd γ pg r
  refine ⟨_,fn,_,hn,load,?_,est.trans_eq ?_⟩
  · have a : Endpoint.Candidate (core v.R v.z) δ T := .inr t
    have d : Endpoint.Candidate (core v.S v.w \ core v.R v.z) ε S := .inr s
    rw [materialDensityError,t.moved,s.moved]
    have h' := a.density_bound w.map w.smooth (inner_side v) (mul_nonneg pm pp) pg
    have k := d.density_bound w.map w.smooth (middle_side u) (mul_nonneg pm pq) pg
    have hi := compression_pos (a.mass (inner_side v) γ) w.map.pos pg (mul_nonneg pm pp)
    have ho := compression_pos (d.mass (middle_side u) γ) w.map.pos pg (mul_nonneg pm pq)
    exact (Endpoint.combine (by positivity) (by positivity) hi ho (mul_nonneg pm (le_min pp pq))
      (mul_le_mul_of_nonneg_left (min_le_left p q) pm)
      (mul_le_mul_of_nonneg_left (min_le_right p q) pm) h' k).trans
      (mul_le_mul_of_nonneg_right (Euler.volume_bound u w.map) (add_nonneg hi ho))
  · simp only [Trial.changeEnergy,r,t.energy w.map (inner_side v),s.energy w.map (middle_side u)]
    rw [vacuum_change (outer_side u).md w.smooth w.map,h,gap_image w.map]
    simp only [base,potential,show ⇑(Homeomorph.refl Space) = id from rfl,image_id]
    ring

end Evolution
end Nonlinear
end WallPath
end GraphMetric
end Persist
end PlasmaLean.Circular.Construction.Flow
