/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularWallShellMove
public import PlasmaLean.Design.CircularWallClockClose

/-! # Arbitrarily thin vacuum shells with a magnetic outer boundary -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow
open Set Filter Topology Fields MeasureTheory Real
open scoped Interval
open PolynomialField Vacuum Design.RationalStellarator Real Rotation
open Harmonic Axis Control Forms Contract CircleEquation
open PlasmaLean.Circular.CoilControl.Newton

namespace Persist
open Metric

open PhaseData RotationSeries

theorem Barriers.shell {i : ClockFace} {U : Set Space} (h : Barriers i U)
    (pos : ∀ a t, 0 < i.R a t) (vac : VacuumField U i.Y)
    (ne : (core i.R i.z).Nonempty) (cp : IsCompact (closure (core i.R i.z)))
    {V : Set Space} (op : IsOpen V) (sub : range i.toTestFace.map ⊆ V) (inc : V ⊆ U)
    (ε : ℝ) (pe : 0 < ε) :
    ∃ (R z : ℝ → ℝ → ℝ) (α : ℝ), Irrational α ∧
      (∀ L : ℝ, 0 < L → FieldTorus (L • i.Y) R z α) ∧ EmbeddedTorus R z ∧
      AnalyticOnNhd ℝ (torusMap R z) univ ∧ range (torusMap R z) ⊆ V ∧
      Disjoint (range (torusMap R z)) (closure (core i.R i.z)) ∧
      WallShell i V R z ∧
      C1Move (sweptMap i.Y i.sectionCurve (2*π*i.ω) 0) (torusMap R z) ε := by
  have v := vac.mono op inc
  have ref := i.clock_reference pos v sub
  have eq := i.clock_reference_range pos v sub
  obtain ⟨δ,pd,move⟩ := i.shell_move ref.2.2.2.2.1 eq ne cp op sub
  obtain ⟨d,hd,close⟩ := i.clock_close pos v sub _ (lt_min pd pe)
  obtain ⟨k,_,go⟩ := h V op sub inc
  obtain ⟨β,Y,y,tor⟩ := go (d/2) (half_pos hd)
  obtain ⟨t,dis⟩ := tor 0
  have near := close k _ β Y (half_lt_self hd) y t
  obtain ⟨irr,field,_,_,emb,an,inside⟩ := t
  refine ⟨_,_,_,irr,field,emb,an,inside,dis,move emb dis ?_,?_⟩
  · exact fun q => ⟨(near q).1.trans (min_le_left _ _),(near q).2.trans (min_le_left _ _)⟩
  · exact fun q => ⟨(near q).1.trans (min_le_right _ _),(near q).2.trans (min_le_right _ _)⟩

end Persist

end PlasmaLean.Circular.Construction.Flow
