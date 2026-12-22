/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularWallNestedGraphs

/-! # Finite comparison for graph cores without prescribed ambient maps -/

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

open PhaseData
namespace ThreeRegions

theorem graph_comparison {i o : CurvedFace} {R z S w : ℝ → ℝ → ℝ}
    (ei : EmbeddedTorus R z) (eo : EmbeddedTorus S w)
    (ri : range i.toTestFace.map = range (torusMap R z))
    (ro : range o.toTestFace.map = range (torusMap S w))
    (oi : i.Outward (PhaseData.core R z)) (oo : o.Outward (PhaseData.core S w))
    (nested : PhaseData.core R z ⊆ PhaseData.core S w) (common : i.Y = o.X)
    {U V : Set Space} (ou : IsOpen U) (ov : IsOpen V)
    (su : range i.toTestFace.map ⊆ U) (sv : range o.toTestFace.map ⊆ V)
    (cx : ContinuousOn i.X U) (cy : ContinuousOn i.Y U)
    (ox : ContinuousOn o.X V) (oy : ContinuousOn o.Y V) :
    ∀ W : Set Space, MeasurableSet W → PhaseData.core S w ⊆ W →
    circle 0 ∈ PhaseData.core R z → range i.toTestFace.map ⊆ PhaseData.core S w →
    range o.toTestFace.map ⊆ interior W →
    ∃ d : ℝ, 0 < d ∧ ∀ (m : i.Motion) (n : o.Motion) (s : ℝ),
    ContDiff ℝ 1 (fun q => m.h q s) → ContDiff ℝ 1 (fun q => n.h q s) →
    i.Descends (fun q => m.h q s) → o.Descends (fun q => n.h q s) →
    (∀ q, |m.h q s| < d) → (∀ q, |n.h q s| < d) →
    (∀ q r, m.a q r = i.factorAt (r,q)) → (∀ q r, n.a q r = o.factorAt (r,q)) →
    let D := i.graphCore (fun q => m.h q s)
    let E := o.graphCore (fun q => n.h q s)
    D ⊆ E ∧ E ⊆ W ∧ ∀ (γ L μ : ℝ) (u : ThreeRegions γ), 0 < L →
    L^2*m.t = μ*(u.core.p-u.shell.p) → L^2*n.t = μ*(u.shell.p-u.vacuum.p) →
    u.core.Mapped (PhaseData.core R z) (D) (L • i.X) →
    u.shell.Mapped (PhaseData.core S w \ PhaseData.core R z) (E \ D) (L • i.Y) →
    u.vacuum.Mapped (W \ PhaseData.core S w) (W \ E) (L • o.Y) →
    u.Sweeps m n L μ s ∧ u.energy L μ = u.bulk L μ + m.work s + n.work s := by
  intro W mw fw axis inner outer
  obtain ⟨a,ε,pa,pe,comp⟩ := domain_comparison ei eo ri ro oi oo nested common ou ov su sv cx cy ox oy
  obtain ⟨b,pb,go⟩ := CurvedFace.nested_graphs ri ro axis nested inner fw outer
  refine ⟨min b (min a ε),lt_min pb (lt_min pa pe),?_⟩
  intro m n s cm cn dm dn hm hn am an D E
  obtain ⟨nd,wall,Φ,bi,bo,im,om,_,sm⟩ := go _ _ cm.continuous cn.continuous dm dn
    (fun q => (lt_min_iff.mp (hm q)).1) (fun q => (lt_min_iff.mp (hn q)).1)
  have close := sm ε pe (fun q => (lt_min_iff.mp (lt_min_iff.mp (hm q)).2).2)
    (fun q => (lt_min_iff.mp (lt_min_iff.mp (hn q)).2).2)
  refine ⟨nd,wall,?_⟩
  intro γ L μ u pl l k h₀ h₁ h₂
  have proof := comp Φ Φ m n s close close cm cn dm dn
    (fun q => (lt_min_iff.mp (lt_min_iff.mp (hm q)).2).1)
    (fun q => (lt_min_iff.mp (lt_min_iff.mp (hn q)).2).1)
    am an bi bo W γ L μ u mw fw
  rw [im,om] at proof
  exact proof wall nd pl l k h₀ h₁ h₂

end ThreeRegions

end Persist

end PlasmaLean.Circular.Construction.Flow
