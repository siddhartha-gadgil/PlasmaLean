/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularWallMovement
public import PlasmaLean.Design.CircularWallRegionMap

/-! # Derivation of the three pressure sweep identities from mapped domains -/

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

namespace ThreeRegions
variable {γ L μ s : ℝ} {i o : CurvedFace}

structure MappedLayers (u : ThreeRegions γ) (m : i.Motion) (n : o.Motion)
    (L μ s : ℝ) where
  D : Set Space
  E : Set Space
  D' : Set Space
  E' : Set Space
  W : Set Space
  U : Set Space
  V : Set Space
  md : MeasurableSet D
  me : MeasurableSet E
  md' : MeasurableSet D'
  me' : MeasurableSet E'
  mw : MeasurableSet W
  nested : D ⊆ E
  moved : D' ⊆ E'
  outer : E ⊆ W
  fixedWall : E' ⊆ W
  inside : m.Moved s D D' U
  outside : n.Moved s E E' V
  core : u.core.Mapped D D' (L • i.X)
  shell : u.shell.Mapped (E \ D) (E' \ D') (L • i.Y)
  vacuum : u.vacuum.Mapped (W \ E) (W \ E') (L • o.Y)
  common : i.Y = o.X
  first : L^2*m.t = μ*(u.core.p-u.shell.p)
  second : L^2*n.t = μ*(u.shell.p-u.vacuum.p)
  cx : ContinuousOn i.X U
  cy : ContinuousOn i.Y U
  ox : ContinuousOn o.X V
  oy : ContinuousOn o.Y V

variable {u : ThreeRegions γ} {m : i.Motion} {n : o.Motion}

theorem MappedLayers.sweeps (a : u.MappedLayers m n L μ s) : u.Sweeps m n L μ s := by
  have cont {U : Set Space} {F : Space → Space} (p : ℝ) (c : ContinuousOn F U) :
      ContinuousOn (totalPressure L μ p F) U :=
    continuousOn_const.add ((((continuousOn_const (c := L)).smul c).norm.pow 2).div_const 2)
  obtain ⟨ca,ea⟩ := a.inside.sweep _ (cont u.core.p a.cx)
  obtain ⟨cb,eb⟩ := a.inside.sweep _ (cont u.shell.p a.cy)
  obtain ⟨cc,ec⟩ := a.outside.sweep _ (cont u.shell.p a.ox)
  obtain ⟨cd,ed⟩ := a.outside.sweep _ (cont u.vacuum.p a.oy)
  obtain ⟨g₁,l₁⟩ := a.inside.change
  obtain ⟨g₂,l₂⟩ := a.outside.change
  refine ⟨a.common,a.first,a.second,ca,cb,cc,cd,?_,?_,?_⟩
  · obtain ⟨d,e⟩ := a.core.integrable μ
    rw [a.core.pressure μ,ea,integral_gain_loss a.md a.md' g₁ l₁ d e]
    rfl
  · obtain ⟨d,e⟩ := a.shell.integrable μ
    have ch := shell_gain_loss a.md a.me a.md' a.me' a.nested a.moved g₁ l₁ g₂ l₂ d e
      (a.inside.plus _ (cont u.shell.p a.cy)) (a.inside.minus _ (cont u.shell.p a.cy))
    rw [a.shell.pressure μ,ec,eb,← a.common,ch]
    rfl
  · obtain ⟨d,e⟩ := a.vacuum.integrable μ
    obtain ⟨gain,loss⟩ := complement_gain_loss a.outer a.fixedWall g₂ l₂
    rw [a.vacuum.pressure μ,ed,
      integral_gain_loss (a.mw.diff a.me) (a.mw.diff a.me') gain loss d e]
    unfold CurvedFace.change
    ring

theorem MappedLayers.energy (a : u.MappedLayers m n L μ s) (pl : 0 < L) :
    u.energy L μ = u.bulk L μ + m.work s + n.work s :=
  u.comparison m n pl a.sweeps

end ThreeRegions

end Persist

end PlasmaLean.Circular.Construction.Flow
