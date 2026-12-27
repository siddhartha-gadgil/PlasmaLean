/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphWallIdeal

/-! # All-mode wall positivity and the retained pulse on the same current tubes -/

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
open CoilControl CoilControl.SmoothBoundary
open Fields.QSRank
open scoped RealInnerProductSpace
namespace GraphMetric

open CurvedFace Frequency

/-- The normal graph, wall, vacuum and ideal form are all attached to the
same corrected surfaces. The reference gap is chosen before perturbation. -/
structure WallData {K : Set Space} {l : ℝ} {j : Jet K 0} {A B G F : Map3}
    (v : TraceVacuum l j A B G F) (H : Space → Space) (μ p q b : ℝ)
    (i o : CurvedFace) (U V D W : Set Space) (Ψ : Space ≃ₜ Space) (C : ℝ) : Prop where
  pressure : AtPressure μ p q v H
  ref : ReferenceStack i o l μ p q U V D
  axis : circle 0 ∈ core i.R i.z
  wall : WallBuffer o K W
  parallel : ∃ a ∈ Ioo 0 b, W = thickening a (closure (core o.R o.z))
  reg : RegularMove Ψ
  fix : EqOn Ψ id Wᶜ
  keep : Ψ '' W = W
  first : movedPoint Ψ i = torusMap v.R v.z
  last : movedPoint Ψ o = torusMap v.S v.w
  inner : Ψ '' core i.R i.z = core v.R v.z
  outer : Ψ '' core o.R o.z = core v.S v.w
  gap : closure (core v.S v.w) ⊆ W
  pos : 0 < C
  lower : WallLower v H i o Ψ W C
  stable : WallStable v H i o Ψ W μ p q C

def StableWall (μ p q b : ℝ) : CoilRequirement := fun v H =>
  ∃ i o U V D W Ψ C, WallData v H μ p q b i o U V D W Ψ C

theorem stable_wall_choice {μ p q b : ℝ} (hp : 0 < μ) (pp : 0 ≤ p) (pq : 0 ≤ q)
    (pb : 0 < b) :
    ∃ C : CurvedFace → CurvedFace → ℝ → Prop, ByNarrowing C ∧
      ByTracing μ p q C (StableWall μ p q b) := by
  obtain ⟨C,hc,hd⟩ := conducting_choice μ p q pb
  refine ⟨C,hc,?_⟩
  intro i o l U V D K pl r c cp inside
  obtain ⟨E,near,ok⟩ := hd pl r c cp inside
  refine ⟨E,near,?_⟩
  intro j x y A B G F v H e xi yo pr
  obtain ⟨u,w,S,L,M,W,Ψ,J,rs,axis,wall,parallel,reg,fix,keep,mi,mo,ei,eo,gap,pj,low⟩ :=
    ok v H e xi yo pr
  obtain ⟨Ω,vac,sub,ej⟩ := pr.2.2.1
  exact ⟨u,w,S,L,M,W,Ψ,J,pr,rs,axis,wall,parallel,reg,fix,keep,mi,mo,ei,eo,gap,pj,low,
    wall_stable v hp pp pq rs axis wall reg mi mo ei eo gap vac sub ej pj low⟩

/-- At any two strictly ordered positive pressures and any positive gap
ceiling and period tolerance, all plasma motions satisfy the energy bound. -/
theorem coil_wall (μ p q τ b : ℝ) (hp : 0 < μ) (pq : q < p)
    (qh : 0 < q) (pt : 0 < τ) (pb : 0 < b) :
    WeakCoilFamily μ p q τ (StableWall μ p q b) := by
  obtain ⟨C,hc,hd⟩ := stable_wall_choice hp (qh.trans pq).le qh.le pb
  exact coil_weak_select μ p q τ hp pq qh pt hc hd

/-- The two homogeneous retained-ash cells, marked tori, exact jumps
and fixed-wall stability hold for one family of corrected windings. -/
theorem coil_wall_retained (μ τ b : ℝ) (hp : 0 < μ) (pt : 0 < τ) (pb : 0 < b) :
    WithRetention μ τ (StableWall μ 480652.9902 432587.69118 b) := by
  obtain ⟨C,hc,hd⟩ := stable_wall_choice hp (p := 480652.9902) (q := 432587.69118)
    (by norm_num) (by norm_num) pb
  exact coil_retained_select μ τ hp pt hc hd

end GraphMetric
end Persist
end PlasmaLean.Circular.Construction.Flow
