/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphAuditVessel
public import PlasmaLean.Design.CircularMovingGraphAxisAuditSlopes
public import PlasmaLean.Design.CircularMovingGraphSolidSpine
public import PlasmaLean.Design.CircularMovingGraphWallFiniteFreeMagnetic
public import PlasmaLean.Design.CircularMovingGraphWallL2Corrected
public import PlasmaLean.Design.CircularMovingGraphAuditUniform
public import PlasmaLean.Design.CircularMovingGraphWallL2AllTraces
public import PlasmaLean.Design.CircularMovingGraphWallLinearStressStable

/-! # A common vessel, winding and axis with two physical frames -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow
open Set Filter Topology Fields MeasureTheory Real
open scoped Interval
open PolynomialField Vacuum Design.RationalStellarator Real Rotation
open Harmonic Axis Control Forms Contract CircleEquation
open PlasmaLean.Circular.CoilControl.Newton

namespace Persist.GraphMetric
open PhaseData Frequency CoilControl CoilControl.SmoothBoundary CurvedFace
open scoped RealInnerProductSpace ContDiff
open Fields.QSRank

open WallPath.Nonlinear Stress Metric
open Liouville PlasmaLean.Design.ShapedWallSheet

open CurvedFace

open AmbientShift TraceProduct

/-- An assertion about the same physical traces, charts and wall. -/
abbrev WallConclusion := ∀ {K : Set Space} {l : ℝ} {j : Jet K 0}
    {A B D E : AnglePoint → Space}, TraceVacuum l j A B D E →
    (Space → Space) → CurvedFace → CurvedFace → (Space ≃ₜ Space) → Set Space → ℝ → Prop

/-- The fixed vessel and the two rotation numbers are chosen before
the circular windings. Only then is the common thickness allowed to vary. -/
def VesselFamily (μ p q τ b : ℝ) (extra : WallConclusion) : Prop :=
    ∃ (l : ℝ) (Q : Poly) (s t : InteriorSeed Q) (K : Set Space), 0 < l ∧
      IsHarmonic Q ∧ Seed.Fits Q ∧ IsCompact K ∧
    ∃ (i o : CurvedFace) (U V D W : Set Space) (a c C : ℝ),
      ReferenceStack i o l μ p q U V D ∧
      a ∈ Ioo 0 b ∧ W = thickening a (closure (core o.R o.z)) ∧
      WallBuffer o K W ∧ 0 < c ∧ 0 < C ∧
      (∃ (M : CurvedFace → ℝ → ℝ) (δ : ℝ), 0 < δ ∧ StableLoads M i o l W δ C ∧
        ReferenceBounds i l (M i l) ∧ ReferenceBounds o l (M o l)) ∧
      WallL2.FixedNeighbourhood i o l W C ∧ WallL2.AllTraces i o l W C ∧
    ∃ (N : ℕ) (m : Fin N → Mount), 0 < N ∧ (∀ k, LoopOK K (m k).line) ∧
      ∀ᶠ ρ : ℝ in 𝓝[>] 0, 0 < ρ ∧
        Pairwise (fun k h => Disjoint ((m k).tube ρ) ((m h).tube ρ)) ∧
        (∀ k, Disjoint ((m k).tube ρ) (closure W)) ∧
        ∃ amps : Fin N → ℝ,
        let J := totalCurrent m ρ amps
        let H := volumeField μ J
        let O := ⋃ k, (m k).tube ρ
        0 < volume (Function.support J) ∧
        ∃ (j : Jet K 0) (A B G F : AnglePoint → Space) (v : TraceVacuum l j A B G F),
          let X := v.field H
          let T := core v.R v.z
          let L := torusMap v.R v.z
          let M := torusMap v.S v.w
          j = jet K 0 H ∧ SpatialFamily m ρ μ amps K (v.pressure p q) X ∧
          Stress.Equilibrium Oᶜ μ (v.pressure p q) X ∧
          (∀ φ, |Stress.meridional L v.G φ / μ| ∈ Ioo 0 τ) ∧
          Stress.ZeroPeriod M (H + v.correction.Y) ∧
          TraceGap (v.F ∘ L) (v.G ∘ L) (l*c) ∧
          TraceGap (v.G ∘ M) ((H + v.correction.Y) ∘ M) (l*c) ∧
          FluxFrame L (v.F ∘ L) (v.G ∘ L) ∧
          FluxFrame M (v.G ∘ M) ((H + v.correction.Y) ∘ M) ∧
          CoreStrength T (l⁻¹ • X) ∧
          (¬ ∀ θ : ℝ, ∀ x ∈ T, Design.RationalStellarator.rotZ θ x ∈ T → ‖X (Design.RationalStellarator.rotZ θ x)‖ = ‖X x‖) ∧
          VacuumField T X ∧ GlobalMagnetic X ∧ AxisAudit.CenteredPair s t X T ∧
          AxisAudit.Oriented s t X ∧
          (Solid.Filled i.R i.z ∧ Solid.Filled o.R o.z) ∧
          (Solid.Filled v.R v.z ∧ Solid.Filled v.S v.w) ∧
          closure (core v.S v.w) ⊆ W ∧
          ∃ (Ψ : Space ≃ₜ Space) (u : WallData v H μ p q b i o U V D W Ψ C),
            (∃ L : Set Space, IsCompact L ∧ L ⊆ W ∧ EqOn Ψ id Lᶜ) ∧
            (∃ x y : ScalarModes, movedPoint Ψ i = i.chart (synthesis 19 x) ∧
              movedPoint Ψ o = o.chart (synthesis 19 y)) ∧
            WallLowerL2 v H i o Ψ W C ∧
            WallL2.AtFlux i o Ψ v.F v.G (H + v.correction.Y) W C ∧
            PlasmaBeta μ p q v H ∧ WallLinear.Dynamic u ∧ WallLinear.Audit.PhysicalGroup u ∧
            WallLinear.Stress.Linear u ∧
            (∀ f g X Y, PlasmaMotion i o Ψ f g X Y →
              ContDiff ℝ 2 X → ContDiff ℝ 2 Y →
              ∃ T Φ, WallPath.PhysicalVariation v H i o W Ψ μ p q f g X Y T Φ) ∧
            Coercive v H μ p q i o Ψ W C ∧
            extra v H i o Ψ W C

theorem vessel_family (μ p q τ b : ℝ) (hp : 0 < μ) (pq : q < p)
    (qh : 0 < q) (pt : 0 < τ) (pb : 0 < b) (extra : WallConclusion)
    (prove : ∀ {K : Set Space} {l : ℝ} {j : Jet K 0}
      {A B D E : AnglePoint → Space} {v : TraceVacuum l j A B D E}
      {H : Space → Space} {i o : CurvedFace} {Ψ : Space ≃ₜ Space} {W U V Z : Set Space} {C : ℝ},
      WallData v H μ p q b i o U V Z W Ψ C →
      (∀ y ∈ K, infDist y mirrorAxis < 1) →
      (∀ φ, |Stress.meridional (torusMap v.R v.z) v.G φ / μ| ∈ Ioo 0 τ) →
      Stress.ZeroPeriod (torusMap v.S v.w) (H + v.correction.Y) →
      GlobalMagnetic (v.field H) → extra v H i o Ψ W C) :
    VesselFamily μ p q τ b extra := by
  obtain ⟨M,hc,choose⟩ := fixed_wall_input hp pq qh pb

  obtain ⟨l,pl,_,i,o,U,V,D,r,selected,refineAxis,P,hx,hh,fit,H,u₁,u₂,r₁,r₂,ch,sh,s₁,s₂,sep,inc,nest,
    strict,out,pr,ri,ps,so,K,I,cp,inside,thin,vac,go⟩ :=
    coil_equilibrium_pulse_narrow hc μ p q τ 0 hp pq qh pt
  let _ : CompactSpace ↥K := isCompact_iff_compactSpace.mp cp
  obtain ⟨c,pc,near⟩ := near_trace_gap i o
  obtain ⟨W,a,δ,C,E,pa,ew,u,pδ,pc',stable,b₁,b₂,close,derive⟩ := choose r selected cp inside
  obtain ⟨Q,hQ,fQ,s,o₁,S,ε,cS,sS,pε,finish⟩ := AxisAudit.prepare_oriented refineAxis hx pl
  have both : NearTraces i o ({t : TraceTuple |
      TraceGap (evaluated t.2.1) (evaluated t.2.2.1) c ∧
      TraceGap (evaluated t.2.2.2.1) (evaluated t.2.2.2.2) c} ∩ E) :=
    fun A B G F a b g f => inter_mem (near A B G F a b g f) (close A B G F a b g f)
  have faces : IsCompact (range i.toTestFace.map ∪ range o.toTestFace.map) :=
    i.emb.periodicTorus.isCompact_range_torusMap.union o.emb.periodicTorus.isCompact_range_torusMap
  obtain ⟨R,_,ball⟩ := faces.isBounded.subset_ball_lt 0 0
  obtain ⟨N,m,ok,coils⟩ := go 0 univ univ_mem _ both (Metric.ball 0 R)ᶜ isOpen_ball.isClosed_compl
    (disjoint_left.mpr fun _ h g => h (ball (.inl g)))
    (disjoint_left.mpr fun _ h g => h (ball (.inr g))) S cS sS 0 ε pε
  obtain ⟨_,_,_,_,_,_,_,_,_,_,nz,_⟩ := coils.exists
  refine ⟨l,Q,s,o₁,K,pl,hQ,fQ,cp,i,o,U,V,D,W,a,c,C,r,pa,ew,u,pc,pc',
    ⟨M,δ,pδ,stable,b₁,b₂⟩,WallL2.nearby r u stable pδ pl b₁ b₂,
    WallL2.all_traces r u stable pδ pl b₁ b₂,N,m,nz.1,ok,?_⟩
  filter_upwards [coils,self_mem_nhdsWithin] with ρ h pos
  obtain ⟨clear,dis,b,x,y,t,z,w,dens,nz,pv,bnd,cp',away,supp,vac',eq,A,B,G,F,⟨e,trace⟩,
    ji,jo,v,inn,outer,mer,zero,moved,sc,vf,acc,d₁,d₂,f₁,f₂,ctr,flow,strong,pair,_,_,bal⟩ := h
  have coreVac := v.vacuum_field_core (volumeField μ (totalCurrent m ρ b)) vf
  obtain ⟨g₁,g₂⟩ := physical_gaps v pl e.1 e.2 vac' away eq
  obtain ⟨fr₁,fr₂⟩ := moved_frames i o r.pi r.po v inn outer pl pc e.1 e.2 vac' away eq
  obtain ⟨axes,orientation⟩ := finish v (volumeField μ (totalCurrent m ρ b)) vf
    (subset_union_left.trans sc) (fun y hy => acc.1 y (.inl hy))
  obtain ⟨Ψ,wd,support,lower⟩ := derive v _ trace inn outer ⟨pl,ctr,⟨_,vac',away,eq⟩,ji,jo⟩
  have full := wd.global_magnetic (coil_global ok clear μ b)
  have low := lower ⟨l*c,mul_pos pl pc,g₁,g₂⟩
  have flux : WallL2.AtFlux i o Ψ v.F v.G (volumeField μ (totalCurrent m ρ b) + v.correction.Y) W C :=
    WallL2.AtTests.flux (WallL2.actual_tests wd low) wd.ref wd.wall
    (wd.reg.smooth.of_le (by norm_num)) wd.reg.invert
  have lin := WallLinear.dynamic wd hp (qh.trans pq) qh
  refine ⟨pos,dis,fun k => (clear k).2.2.mono_right (u.inside.trans interior_subset),
    b,pv,_,_,_,_,_,v,eq,spatial_family pos ok clear dis nz.2.1 pv bal,
    bal,mer,zero,g₁,g₂,fr₁,fr₂,strong,?_,coreVac,full,axes.centered (v.dom.ci.isBounded.subset subset_closure),
    orientation,Solid.reference wd,Solid.corrected wd,wd.gap,Ψ,wd,support,
    ⟨x,y,wd.first.trans inn,wd.last.trans outer⟩,low,flux,
    wd.pressure.positiveVolumeBeta hp pq qh,lin,WallLinear.Audit.physical_group wd lin hp,
    WallLinear.Stress.stable wd hp (qh.trans pq) qh,
    fun _ _ _ _ => WallPath.physical_variation wd hp,
    coercive wd hp.le (qh.trans pq).le qh.le,prove wd thin mer zero full⟩
  intro symm
  apply strong.not_axisymmetric
  intro θ x hx hr
  simp only [Pi.smul_apply,norm_smul,symm θ x hx hr]


end Persist.GraphMetric
end PlasmaLean.Circular.Construction.Flow
