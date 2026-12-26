/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingStackPeriod
public import PlasmaLean.Design.CircularMovingSheetExterior
public import PlasmaLean.Design.CircularMovingVacuumJet

/-! # An incident field and its finite-energy correction for the pressure stack -/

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

open PhaseData Stress RotationSeries
open scoped Classical

open CoilControl SmoothBoundary

theorem CoerciveShellStack.incident {R z S w : ℝ → ℝ → ℝ} {F G : Space → Space}
    {L μ p q x τ : ℝ} {j : CurvedFace}
    (o : CoerciveShellStack j R z S w F G L μ p q 0 x 0 τ)
    (pos : ∀ a u, 0 < S a u)
    (small : ∀ y ∈ closure (core S w), infDist y mirrorAxis < 1)
    (pl : 0 < L) (pm : 0 < μ) (ρ : ℝ) (pr : 0 < ρ) :
    ∃ i : CurvedFace, i.X = G ∧ i.ω = x ∧ core i.R i.z = core S w ∧
      range i.toTestFace.map = range (torusMap S w) ∧
      ∃ (d s : CurvedFace) (β : ℝ), Irrational β ∧
        (∃ γ : ℝ, 0 < γ ∧ β ∈ retained γ 3) ∧
        FieldTorus (L • i.Y) d.R d.z β ∧
        C1Move (sweptMap i.Y i.sectionCurve (2*π*i.ω) 0) (torusMap d.R d.z) ρ ∧
        let B := L • i.Y
        let H := d.terminatingField B
        let Ω := (range d.toTestFace.map)ᶜ
        VacuumField Ω H ∧ EqOn B (H - i.terminatingField B) (i.annulus d) ∧
        (∃ a : HarmonicSide (core i.R i.z)ᶜ, MemLp a.Y 2 volume ∧
          EqOn a.Y (B-H) (range i.toTestFace.map) ∧
          EqOn a.Y (-i.terminatingField B) (closure (core i.R i.z))ᶜ) ∧
        s.Outward (core s.R s.z) ∧ (∀ a u, 0 < s.R a u) ∧
        IsCompact (closure (core s.R s.z)) ∧ closure (core s.R s.z) ⊆ Ω ∧
        (∀ y ∈ closure (core s.R s.z), infDist y mirrorAxis < 1) ∧
        ∃ K : Set Space, IsCompact K ∧ K ⊆ core s.R s.z ∧ closure (core S w) ⊆ interior K ∧
          (NeumannSolvable s → ∀ [CompactSpace ↥K] (n : ℕ), jet K n H ∈ loopSpan K n μ) ∧
          ∃ V : Set Space, IsOpen V ∧ range i.toTestFace.map ⊆ V ∧ V ⊆ K ∧
            CoerciveShells j p q μ L i V τ ∧
            ∀ A c, WallShell i.toClockFace V A c → closure (core A c) ⊆ K := by
  obtain ⟨δ,W,_,_,_,_,_,_,_,_,_,i,hx,_,hw,_,ran,ei,oi,pi,thin,vi,zero,op,sub,h⟩ :=
    o.observation_period pos small
  obtain ⟨T,b,β,irr,ret,t,emb,an,_,shell,mv,s,os,rs,cs,ins,ts,A,c,e,_,cp,inc,nest,_,_,
    V,ov,sv,_,vk,hv,closed⟩ := h.layer_room oi op sub thin ρ pr
  obtain ⟨d,rd,zd,vh,split,side⟩ := i.shell_exterior oi pi thin vi zero shell emb an (t L pl)
  have sc : closure (core s.R s.z) ⊆ (range d.toTestFace.map)ᶜ := by
    have incl : closure (core s.R s.z) ⊆ core d.R d.z := by rwa [rd,zd]
    exact incl.trans pathComponentIn_subset
  have oa : IsOpen (core A c) :=
    e.periodicTorus.isCompact_range_torusMap.isClosed.isOpen_compl.pathComponentIn _
  refine ⟨i,hx,hw,ei,ran,d,s,β,irr,ret,by rw [rd,zd]; exact t L pl,by rwa [rd,zd],
    vh,split,side,os,rs,cs,sc,ts,_,cp,inc,?_,?_,V,ov,sv,vk.trans subset_closure,hv,
    fun A c w => (closed A c w).trans subset_closure⟩
  · rw [← ei]
    exact nest.trans (interior_maximal subset_closure oa)
  · intro ext _ n
    exact s.vacuum_jet_mem n os cs ext rs ts sc vh inc pm

end Persist
end PlasmaLean.Circular.Construction.Flow
