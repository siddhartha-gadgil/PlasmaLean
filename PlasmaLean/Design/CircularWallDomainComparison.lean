/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularWallMappedLayers

/-! # Finite comparison from the two deformed boundaries -/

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

theorem domain_comparison {i o : CurvedFace} {R z S w : ℝ → ℝ → ℝ}
    (ei : EmbeddedTorus R z) (eo : EmbeddedTorus S w)
    (ri : range i.toTestFace.map = range (torusMap R z))
    (ro : range o.toTestFace.map = range (torusMap S w))
    (oi : i.Outward (PhaseData.core R z)) (oo : o.Outward (PhaseData.core S w))
    (nested : PhaseData.core R z ⊆ PhaseData.core S w) (common : i.Y = o.X)
    {U V : Set Space} (ou : IsOpen U) (ov : IsOpen V)
    (su : range i.toTestFace.map ⊆ U) (sv : range o.toTestFace.map ⊆ V)
    (cx : ContinuousOn i.X U) (cy : ContinuousOn i.Y U)
    (ox : ContinuousOn o.X V) (oy : ContinuousOn o.Y V) :
    ∃ d ε : ℝ, 0 < d ∧ 0 < ε ∧
    ∀ (Φ Ψ : Space ≃ₜ Space) (m : i.Motion) (n : o.Motion) (s : ℝ),
    (∀ x, dist (Φ x) x < ε) → (∀ x, dist (Ψ x) x < ε) →
    ContDiff ℝ 1 (fun q => m.h q s) → ContDiff ℝ 1 (fun q => n.h q s) →
    i.Descends (fun q => m.h q s) → o.Descends (fun q => n.h q s) →
    (∀ q, |m.h q s| < d) → (∀ q, |n.h q s| < d) →
    (∀ q r, m.a q r = i.factorAt (r,q)) → (∀ q r, n.a q r = o.factorAt (r,q)) →
    Φ '' range (torusMap R z) = range (fun q => i.tube (m.h q s,q)) →
    Ψ '' range (torusMap S w) = range (fun q => o.tube (n.h q s,q)) →
    ∀ (W : Set Space) (γ L μ : ℝ) (u : ThreeRegions γ),
    MeasurableSet W → PhaseData.core S w ⊆ W → Ψ '' PhaseData.core S w ⊆ W →
    Φ '' PhaseData.core R z ⊆ Ψ '' PhaseData.core S w → 0 < L →
    L^2*m.t = μ*(u.core.p-u.shell.p) → L^2*n.t = μ*(u.shell.p-u.vacuum.p) →
    u.core.Mapped (PhaseData.core R z) (Φ '' PhaseData.core R z) (L • i.X) →
    u.shell.Mapped (PhaseData.core S w \ PhaseData.core R z) (Ψ '' PhaseData.core S w \ Φ '' PhaseData.core R z) (L • i.Y) →
    u.vacuum.Mapped (W \ PhaseData.core S w) (W \ Ψ '' PhaseData.core S w) (L • o.Y) →
    u.Sweeps m n L μ s ∧ u.energy L μ = u.bulk L μ + m.work s + n.work s := by
  obtain ⟨a,b,pa,pb,inside⟩ := CurvedFace.movement ei ri oi ou su
  obtain ⟨c,f,pc,pf,outside⟩ := CurvedFace.movement eo ro oo ov sv
  refine ⟨min a c,min b f,lt_min pa pc,lt_min pb pf,?_⟩
  intro Φ Ψ m n s sm sn cm cn dm dn hm hn am an bm bn W γ L μ u mw fw gw nd pl l k h₀ h₁ h₂
  have g := inside Φ m s (fun x => (lt_min_iff.mp (sm x)).1) cm dm
    (fun q => (lt_min_iff.mp (hm q)).1) am bm
  have h := outside Ψ n s (fun x => (lt_min_iff.mp (sn x)).2) cn dn
    (fun q => (lt_min_iff.mp (hn q)).2) an bn
  have di : IsOpen (PhaseData.core R z) :=
    ei.periodicTorus.isCompact_range_torusMap.isClosed.isOpen_compl.pathComponentIn _
  have de : IsOpen (PhaseData.core S w) :=
    eo.periodicTorus.isCompact_range_torusMap.isClosed.isOpen_compl.pathComponentIn _
  let reg : u.MappedLayers m n L μ s :=
    ⟨_,_,_,_,W,U,V,di.measurableSet,de.measurableSet,(Φ.isOpenMap _ di).measurableSet,
      (Ψ.isOpenMap _ de).measurableSet,mw,nested,nd,fw,gw,g,h,h₀,h₁,h₂,common,l,k,cx,cy,ox,oy⟩
  exact ⟨reg.sweeps,reg.energy pl⟩

end ThreeRegions

end Persist

end PlasmaLean.Circular.Construction.Flow
