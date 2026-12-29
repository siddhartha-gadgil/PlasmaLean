/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphWallFiniteEvolutionHomologyPulse

/-! # Two signs of volume change at arbitrarily small cost on one device -/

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

open Material WallVacuum Interior
namespace Homology

open Drift

open Stress Hyperbolic

variable {τ b : ℝ} (w : Device τ b) {ρ σ ε η k L T t s : ℝ} {φ : Space → ℝ}
    {P : ℝ → Space ≃ₜ Space}

/-- The time and the family are chosen before both tolerances.
All sufficiently small nonzero rates work, including both signs. -/
theorem pulses (pr : 0 < ρ) (ps : 0 < σ) :
    ∃ T > (0:ℝ), ∃ P : ℝ → ℝ → Space ≃ₜ Space, ∀ ε > 0, ∀ η > 0,
      ∃ δ > 0, ∀ k ∈ Icc (-δ) δ, k ≠ 0 → Pulse w ρ σ T ε η k (P k) := by
  obtain ⟨φ,T,Z,P,h⟩ := Homology.existence w.wall pulsePermeability_pos
    (by norm_num) pr ps 1 one_pos
  have d := h.cut
  have o := h.positive
  have i := inner_side w.v
  have j := shell_side w.wall
  have b := rest_limit d one_pos o h.run h.limit i (middle_side w.wall)
  refine ⟨T,o,P,?_⟩
  intro ε pε η pη
  obtain ⟨u,pu,f⟩ := small_cap (fixedMass w ρ σ) pε
  obtain ⟨r,q,g⟩ := b u pu.1
  obtain ⟨s,m,z⟩ := b η pη
  apply Homology.small_interval
  filter_upwards [Icc_mem_nhds (neg_lt_zero.mpr q) q,Icc_mem_nhds (neg_lt_zero.mpr m) m,
    jets_close d one_pos o j w.v.dom.oo h.run h.limit pη,
    jets_closure d one_pos o j w.v.dom.oo h.run h.limit i pη] with k hr hs c l
  intro n
  obtain ⟨a,v⟩ := g _ hr
  have y := h.run _ a
  have u (t) (ht : t ∈ Icc 0 T) := h.smooth k t ⟨(neg_nonpos.mpr o.le).trans ht.1,ht.2⟩
  obtain ⟨p,e⟩ := energy_bounds w pr ps o d y.slice n v
  exact ⟨n,h.solve _ a,y.regular d o w.v.dom.oi w.v.dom.oo i j u,y.closed_regular d o i j u,
    ⟨p,fun t ht => ⟨(e t ht).1,(e t ht).2.trans_lt f⟩⟩,
    fun _ ht => marked w (y.slice _ ht) d,
    fun _ ht _ hx => (y.slice _ ht).core_state d hx _,y.scale,
    fun _ ht _ hx => (y.slice _ ht).still d hx,h.volume_eq _ a,h.distinct _ a n,
    (z _ hs).2,c,l.1,l.2⟩

end Homology
end Evolution
end Nonlinear
end WallPath
end GraphMetric
end Persist
end PlasmaLean.Circular.Construction.Flow
