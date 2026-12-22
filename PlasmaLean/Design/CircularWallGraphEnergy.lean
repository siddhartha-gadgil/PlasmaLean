/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularWallMotionGraph
public import PlasmaLean.Design.CircularWallPathBalance
public import PlasmaLean.Design.CircularWallGraphBound
public import PlasmaLean.Design.CircularWallGraphComparison

/-! # Second variation of the physical energy along compatible graph motions -/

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

structure GraphHeight (i : CurvedFace) (h : Plane → ℝ → ℝ) : Prop where
  smooth : ContDiff ℝ 1 (Function.uncurry h)
  start : ∀ q, h q 0 = 0
  per : ∀ᶠ s in 𝓝[≠] (0:ℝ), i.Descends (fun q => h q s)

def graphTerm (i : CurvedFace) (h : Plane → ℝ → ℝ) :=
  i.term (fun q => graphRate h q)

theorem graph_energy {i o : CurvedFace} {R z S w : ℝ → ℝ → ℝ}
    (ei : EmbeddedTorus R z) (eo : EmbeddedTorus S w)
    (ri : range i.toTestFace.map = range (torusMap R z))
    (ro : range o.toTestFace.map = range (torusMap S w))
    (oi : i.Outward (core R z)) (oo : o.Outward (core S w))
    (nested : core R z ⊆ core S w) (common : i.Y = o.X)
    {W : Set Space} (mw : MeasurableSet W) (fw : core S w ⊆ W)
    (axis : circle 0 ∈ core R z) (inner : range i.toTestFace.map ⊆ core S w)
    (outer : range o.toTestFace.map ⊆ interior W)
    {t r : ℝ} (bi : i.Balanced t) (bo : o.Balanced r)
    {h g : Plane → ℝ → ℝ} (ch : GraphHeight i h) (cg : GraphHeight o g)
    {γ L μ A : ℝ} (pl : 0 < L) {u : ℝ → ThreeRegions γ}
    (mapped : ∀ᶠ s in 𝓝[≠] (0:ℝ),
      let D := i.graphCore (fun q => h q s)
      let E := o.graphCore (fun q => g q s)
      L^2*t = μ*((u s).core.p-(u s).shell.p) ∧
      L^2*r = μ*((u s).shell.p-(u s).vacuum.p) ∧
      (u s).core.Mapped (core R z) D (L • i.X) ∧
      (u s).shell.Mapped (core S w \ core R z) (E \ D) (L • i.Y) ∧
      (u s).vacuum.Mapped (W \ core S w) (W \ E) (L • o.Y))
    (lim : Tendsto (fun s => (u s).bulk L μ / s^2) (𝓝[≠] 0) (𝓝 A)) :
    Tendsto (fun s => (u s).energy L μ / s^2) (𝓝[≠] 0)
      (𝓝 (A + graphTerm i h + graphTerm o g)) := by
  obtain ⟨U,ou,su,cx,cy⟩ := bi.ambient
  obtain ⟨V,ov,sv,dx,dy⟩ := bo.ambient
  obtain ⟨δ,pd,comp⟩ := ThreeRegions.graph_comparison ei eo ri ro oi oo nested common ou ov
    su sv cx cy dx dy W mw fw axis inner outer
  obtain ⟨m,mt,mh,mf,ma⟩ := i.motion bi ch.smooth ch.start
  obtain ⟨n,nt,nh,nf,na⟩ := o.motion bo cg.smooth cg.start
  have sm := i.graph_small ch.smooth ch.start ch.per pd
  have sn := o.graph_small cg.smooth cg.start cg.per pd
  have lm := m.limit
  have ln := n.limit
  unfold CurvedFace.Motion.displacement at lm ln
  rw [mf] at lm
  rw [nf] at ln
  apply ((lim.add lm).add ln).congr'
  filter_upwards [mapped,sm,sn,ch.per,cg.per] with s hs si so di do'
  obtain ⟨a,b,x,y,z'⟩ := hs
  have step := comp m n s
    (by rw [mh]; exact ch.smooth.comp (contDiff_id.prodMk contDiff_const))
    (by rw [nh]; exact cg.smooth.comp (contDiff_id.prodMk contDiff_const))
    (by rwa [mh]) (by rwa [nh]) (by rwa [mh]) (by rwa [nh]) ma na
  have cmp := step.2.2 γ L μ (u s) pl (by rwa [mt]) (by rwa [nt])
  rw [mh,nh] at cmp
  rw [(cmp x y z').2,add_div,add_div]

end Persist

end PlasmaLean.Circular.Construction.Flow
