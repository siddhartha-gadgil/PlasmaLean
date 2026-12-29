/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphWallFiniteEvolutionScaleRates

/-! # A common physical interval at fixed mass with four derivatives and both signs of change -/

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

namespace Scale

open Stress Interior Drift

variable {τ b : ℝ} (w : Device τ b) {ρ σ γ ε η a S T L e t s : ℝ} (pl : 0 < L)
    {P : ℝ → Space ≃ₜ Space}

theorem smooth_interval (pr : 0 < ρ) (ps : 0 < σ) (pg : 1 < γ) :
    ∃ T > (0:ℝ), ∃ R > (0:ℝ), ∃ P : ℝ → ℝ → Space ≃ₜ Space,
    ∀ ε > 0, ∀ η > 0, ∀ᶠ a : ℝ in 𝓝[>] 0,
      0 < floor w ρ (rise a) ∧
      Drift.Travelling w ρ σ γ T (floor w ρ (rise a)) ε a (P a) ∧
      OpenRegular (core w.v.R w.v.z) (core w.v.S w.v.w) w.v.F w.v.G (P a) (Icc 0 T) ∧
      Drift.Paired (core w.v.R w.v.z) w.v.G (P a) (Icc 0 T) η ∧
      ∃ s ∈ Ioc 0 T, OppositeRates (P a)
        (core w.v.S w.v.w \ closure (core w.v.R w.v.z)) s (‖rise a‖ / (2*R)) := by
  obtain ⟨φ,T,Z,P,d,h,l,o,m⟩ :=
    uniform_smooth_device w.wall pulsePermeability_pos (by norm_num) pr ps pg 1 one_pos
  obtain ⟨R,pR,r⟩ := h.compression w.wall d
  refine ⟨T,h.positive,R,pR,P ∘ rise,?_⟩
  intro ε pε η pη
  obtain ⟨y,py,small⟩ := small_cap (fixedMass w ρ σ) pε
  obtain ⟨δ,pδ,b⟩ := h.rest w.wall d one_pos l y py.1
  obtain ⟨q,pq,g⟩ := m η pη
  have c : Tendsto rise (𝓝[>] 0) (𝓝 0) := by
    have z : Continuous rise := by unfold rise; fun_prop
    simpa [rise] using (z.tendsto 0).mono_left (nhdsWithin_le_nhds (s:=Ioi 0))
  filter_upwards [eventually_mem_nhdsWithin,c (closedBall_mem_nhds _ pδ),
    c (closedBall_mem_nhds _ pq)] with a pa ha ga
  obtain ⟨i,j⟩ := b _ ha
  have v := (h.run _ i).slice
  have n := rise_ne (show 0 < a from pa).ne'
  obtain ⟨u,z⟩ := kinetic_range w pr ps h.positive d v n j
  refine ⟨u,Drift.travel w pa d (h.solve _ i) ?_,o _ i,(g _ ga).2,r _ i n⟩
  intro t ht
  exact ⟨v _ ht,(z _ ht).1,(z _ ht).2.trans_lt small⟩

end Scale
end Evolution
end Nonlinear
end WallPath
end GraphMetric
end Persist
end PlasmaLean.Circular.Construction.Flow
