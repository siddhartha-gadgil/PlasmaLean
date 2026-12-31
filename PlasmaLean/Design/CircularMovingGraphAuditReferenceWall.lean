/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphAuditCalibrated

/-! # Finite coils with the complete analytic reference and sheet laws -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
open Set Filter Topology Fields MeasureTheory Real
open scoped Interval
open PolynomialField Vacuum Design.RationalStellarator Real Rotation
open Harmonic Axis Control Forms Contract CircleEquation
open PlasmaLean.Circular.CoilControl.Newton

open PhaseData Frequency CoilControl CoilControl.SmoothBoundary CurvedFace
open scoped RealInnerProductSpace ContDiff
open Fields.QSRank

open WallPath.Nonlinear Stress Metric
open Liouville PlasmaLean.Design.ShapedWallSheet

open CurvedFace

open AmbientShift TraceProduct

/-- The fixed polynomial and reference slope precede all physical parameters.
For an arbitrarily large prescribed lower bound on the amplitude, a single
inner reference and current work for every wall ceiling and every requested
neighbourhood of the inner face. The reference and the coil solution thus
use the same fields, labels and physical scale. -/
theorem coil_wall_reference :
    ∃ (P : Poly) (S w : ℝ → ℝ → ℝ) (κ η₀ : ℝ),
      ReferenceAudit.Basis P S w κ η₀ ∧
      ∀ μ p q τ l₀ : ℝ, 0 < μ → q < p → 0 < q → 0 < τ →
      ∃ (l I : ℝ) (i : CurvedFace) (Ω : Set Space), l₀ < l ∧
        ReferenceAudit.Inner P S w κ l μ p q τ I i Ω ∧
        ReferenceAudit.Returns l μ p q τ I i Ω ∧
        ∀ b : ℝ, 0 < b → ∀ N : Set Space, range i.toTestFace.map ⊆ interior N →
          CalibratedVessel P l μ p q τ b I i Ω N := by
  obtain ⟨P,S,w,κ,η,base,run⟩ := ReferenceAudit.reference
  refine ⟨P,S,w,κ,η,base,?_⟩
  intro μ p q τ M hp pq qh pt
  obtain ⟨l,I,i,Ω,big,first,next⟩ := run μ p q τ M hp pq qh pt
  exact ⟨l,I,i,Ω,big,first,next,fun b pb _ hn => calibrated_wall base first next hp pq qh pb hn⟩

/-- Forgetting the reference calibration, support for arbitrary cutoffs,
and the classical sheet equivalence gives the previous full headline. -/
theorem CalibratedVessel.prescribed {P : Poly} {l μ p q τ b I : ℝ}
    {i : CurvedFace} {Ω Z : Set Space} (h : CalibratedVessel P l μ p q τ b I i Ω Z) :
    VesselFamily μ p q τ b (fun v H i o Ψ W C =>
      Meridian.Signed μ τ v H i o Ψ W C ∧
      MemLp v.correction.Y 2 (volume.restrict (core v.S v.w)ᶜ) ∧
      NamedMinimum μ p q v H i o Ψ W C) := by
  obtain ⟨s,t,K,pl,hP,fP,cp,o,V,D,W,a,c,C,_,_,_,r,pa,ew,u,pc,pc',
    loads,near,allT,_,N,m,pn,ok,coils⟩ := h
  refine ⟨l,P,s,t,K,pl,hP,fP,cp,i,o,domain,V,D,W,a,c,C,r,pa,ew,u,pc,pc',
    loads,near,allT,N,m,pn,ok,?_⟩
  filter_upwards [coils] with ρ h
  obtain ⟨pos,dis,clear,b₀,pv,j,A,B,G,F,v,jet,sp,bal,mer,zero,g₁,g₂,fr₁,fr₂,strong,na,
    coreVac,full,axes,orientation,sref,scor,gap,Ψ,wd,support,moved,low,flux,beta,lin,group,
    stable',path,coercive,signed,energy,strict,_⟩ := h
  exact ⟨pos,dis,clear,b₀,pv,j,_,_,_,_,v,jet,sp,bal,mer,zero,g₁,g₂,fr₁,fr₂,strong,na,
    coreVac,full,axes,orientation,sref,scor,gap,Ψ,wd,support,moved,low,flux,beta,lin,group,
    stable',path,coercive,signed,energy,strict⟩

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
