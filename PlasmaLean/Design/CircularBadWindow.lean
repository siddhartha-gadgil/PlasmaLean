/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularJumpDrop
public import PlasmaLean.Design.CircularGermSelection

/-! # Exact vacuum collars with zero circulation on a density-one set of pressure drops -/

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

open Stress PhaseData

def ZeroWindow (K B : Map3) (x : ℝ) :=
  ∃ γ r : ℝ, 0 < γ ∧ 0 < r ∧ ∃ T : Set ℝ, MeasurableSet T ∧ T ⊆ Ioi 0 ∧
    Tendsto (fun h => (volume (T ∩ Ioc 0 h)).toReal / h) (𝓝[>] 0) (𝓝 1) ∧
    ∀ t ∈ T, ∃ y ∈ CoilControl.patch x (2*γ) 1, Irrational y ∧
      ∃ tr : WindingTrace K B t y r 0, tr.HasCollar

theorem zero_window {S w : ℝ → ℝ → ℝ} {B : Map3} {x γ : ℝ}
    (i : EmbeddedTorus S w) (h : MarkedSeed (torusMap S w) B x 0)
    (pg : 0 < γ) (lg : γ ≤ 1) (freq : x ∈ CoilControl.retained (2*γ) 1) :
    ZeroWindow (torusMap S w) B x := by
  obtain ⟨r,pr,T,mt,pt,lim,get⟩ := (h.unmarked rfl).selection pg lg freq
  refine ⟨γ,r,pg,pr,T,mt,pt,lim,?_⟩
  intro t ht
  obtain ⟨y,hy,irr,⟨a⟩⟩ := get t ht
  let tr : WindingTrace (torusMap S w) B t y r 0 :=
    ⟨a.F,a.A,a.X,a.c,a.af,a.aa,a.ax,fun x u => by simpa using a.fx x u,
      a.fu,a.px,a.pu,a.jac,a.xa,a.xu,a.dual,a.jump,a.flow⟩
  exact ⟨y,hy,irr,tr,tr.collar h.ak i⟩

end Persist

end PlasmaLean.Circular.Construction.Flow
