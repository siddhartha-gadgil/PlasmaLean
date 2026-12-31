/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphAuditReferenceCorrection
public import PlasmaLean.Design.CircularMovingGraphAuditReferencePulse
public import PlasmaLean.Design.CircularMovingGraphAuditReferenceLaws
public import PlasmaLean.Design.CircularMovingGraphWallL2Thinner

/-! # The common wall family in an arbitrary prescribed reference neighbourhood -/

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

/-- Realization at the same reference polynomial, first face, signed current
and amplitude. The common vessel and the winding circles precede the
radius quantifier. The same reference faces enjoy the wall estimate
for every smaller positive offset, with the same constant. The height
comparison allows arbitrary smooth cutoffs. -/
def CalibratedVessel (Q : Poly) (l μ p q τ b I : ℝ) (i : CurvedFace)
    (Ω N₀ : Set Space) : Prop :=
    ∃ (s t : InteriorSeed Q) (K : Set Space), 0 < l ∧
      IsHarmonic Q ∧ Seed.Fits Q ∧ IsCompact K ∧
    ∃ (o : CurvedFace) (V D W : Set Space) (a c C : ℝ),
      ReferenceAudit.Outer l μ p q τ I i o Ω V D ∧
      TraceAudit.NormalFamily i o l μ p q τ I D ∧
      closure (core o.R o.z) \ core i.R i.z ⊆ N₀ ∧
      ReferenceStack i o l μ p q domain V D ∧
      a ∈ Ioo 0 b ∧ W = thickening a (closure (core o.R o.z)) ∧
      WallBuffer o K W ∧ 0 < c ∧ 0 < C ∧
      (∃ (M : CurvedFace → ℝ → ℝ) (δ : ℝ), 0 < δ ∧ StableLoads M i o l W δ C ∧
        ReferenceBounds i l (M i l) ∧ ReferenceBounds o l (M o l)) ∧
      WallL2.FixedNeighbourhood i o l W C ∧ WallL2.AllTraces i o l W C ∧
      (∀ a' ∈ Ioo (0:ℝ) a,
        WallL2.AllTraces i o l (thickening a' (closure (core o.R o.z))) C) ∧
    ∃ (N : ℕ) (m : Fin N → Mount), 0 < N ∧ (∀ k, LoopOK K (m k).line) ∧
      ∀ᶠ ρ : ℝ in 𝓝[>] 0, 0 < ρ ∧
        Pairwise (fun k h => Disjoint ((m k).tube ρ) ((m h).tube ρ)) ∧
        (∀ k, Disjoint ((m k).tube ρ) (closure W)) ∧
        ∃ amps : Fin N → ℝ,
        let J := totalCurrent m ρ amps
        let H := volumeField μ J
        let O := ⋃ k, (m k).tube ρ
        0 < volume (Function.support J) ∧
        ∃ (j : Jet K 0) (A B G F : VectorModes)
            (v : TraceVacuum l j (evaluated A) (evaluated B) (evaluated G) (evaluated F)),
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
          (¬ ∀ θ : ℝ, ∀ x ∈ T, Design.RationalStellarator.rotZ θ x ∈ T →
            ‖X (Design.RationalStellarator.rotZ θ x)‖ = ‖X x‖) ∧
          VacuumField T X ∧ GlobalMagnetic X ∧ AxisAudit.CenteredPair s t X T ∧
          AxisAudit.Oriented s t X ∧
          (Solid.Filled i.R i.z ∧ Solid.Filled o.R o.z) ∧
          (Solid.Filled v.R v.z ∧ Solid.Filled v.S v.w) ∧
          closure (core v.S v.w) ⊆ W ∧
          ∃ (Ψ : Space ≃ₜ Space) (u : WallData v H μ p q b i o domain V D W Ψ C),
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
            Meridian.Signed μ τ v H i o Ψ W C ∧
            MemLp v.correction.Y 2 (volume.restrict (core v.S v.w)ᶜ) ∧
            NamedMinimum μ p q v H i o Ψ W C ∧
            Audit.AnyCutoffs μ p q v H i o Ψ W C ∧
            WallLinear.Stress.SheetEquations u

theorem calibrated_wall {Q : Poly} {R z : ℝ → ℝ → ℝ} {κ η l μ p q τ b I : ℝ}
    {i : CurvedFace} {Ω N₀ : Set Space}
    (base : ReferenceAudit.Basis Q R z κ η)
    (first : ReferenceAudit.Inner Q R z κ l μ p q τ I i Ω)
    (get : ReferenceAudit.Returns l μ p q τ I i Ω)
    (hp : 0 < μ) (pq : q < p) (qh : 0 < q) (pb : 0 < b)
    (nb : range i.toTestFace.map ⊆ interior N₀) : CalibratedVessel Q l μ p q τ b I i Ω N₀ := by
  classical
  have pl := first.positive
  obtain ⟨M,hc,choose⟩ := fixed_wall_input hp pq qh pb
  obtain ⟨N',on',in',use₀⟩ := hc i l first.outward pl
  have inc' : range i.toTestFace.map ⊆ interior (N₀ ∩ N') := by
    rw [interior_inter,on'.interior_eq]
    exact subset_inter nb in'
  obtain ⟨o,V,D,outer₀,ctrl,close₀⟩ := get (N₀ ∩ N') inc' 1 one_pos
  have selected := use₀ o (close₀.trans inter_subset_right)
  have local₀ := close₀.trans inter_subset_left
  have r := outer₀.stack
  obtain ⟨P,hx,hh,fit,H,u₁,u₂,r₁,r₂,ch,sh,s₁,s₂,sep,inc,nest,
    strict,out,pr,ri,ps,so,K,I,cp,inside,thin,vac,go⟩ := outer₀.pulse ctrl hp pq qh pl
  let _ : CompactSpace ↥K := isCompact_iff_compactSpace.mp cp
  obtain ⟨c,pc,near⟩ := near_trace_gap i o
  obtain ⟨W,a,δ,C,E,pa,ew,u,pδ,pc',stable,b₁,b₂,close,derive⟩ := choose r selected cp inside
  obtain ⟨a₀,pa₀,core₀⟩ := base.tube
  rw [← first.region] at core₀
  obtain ⟨s,o₁,S,ε,cS,sS,_,_,_,_,pε,finish⟩ :=
    AxisAudit.oriented_persistent base.small base.harmonic base.fits pa₀ pl core₀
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
  have traces := WallL2.all_traces r u stable pδ pl b₁ b₂
  refine ⟨s,o₁,K,pl,base.harmonic,base.fits,cp,o,V,D,W,a,c,C,outer₀,
    TraceAudit.normal_family base first outer₀ hp ctrl,local₀,r,pa,ew,u,pc,pc',
    ⟨M,δ,pδ,stable,b₁,b₂⟩,WallL2.nearby r u stable pδ pl b₁ b₂,
    traces,traces.thinner ew,N,m,nz.1,ok,?_⟩
  filter_upwards [coils,self_mem_nhdsWithin] with ρ h pos
  obtain ⟨clear,dis,b,x,y,t,z,w,dens,nz,pv,bnd,cp',away,supp,vac',eq,A,B,G,F,⟨e,trace⟩,
    ji,jo,v,inn,outer,mer,zero,moved,sc,vf,acc,d₁,d₂,f₁,f₂,ctr,flow,strong,pair,_,_,bal⟩ := h
  have coreVac := v.vacuum_field_core (volumeField μ (totalCurrent m ρ b)) vf
  obtain ⟨g₁,g₂⟩ := physical_gaps v pl e.1 e.2 vac' away eq
  obtain ⟨fr₁,fr₂⟩ := moved_frames i o r.pi r.po v inn outer pl pc e.1 e.2 vac' away eq
  have acc' (y) (hy : y ∈ S) :
      ‖v.field (volumeField μ (totalCurrent m ρ b)) y - (l • target Q) y‖ < ε := by
    rw [TraceVacuum.field,piecewise_eq_of_mem _ _ _ (sc (.inl hy)),← first.base,hx]
    exact (acc.1 y (.inl hy)).1
  obtain ⟨axes,orientation⟩ := finish coreVac (subset_union_left.trans sc) acc'
  obtain ⟨Ψ,wd,support,lower⟩ := derive v _ trace inn outer ⟨pl,ctr,⟨_,vac',away,eq⟩,ji,jo⟩
  have full := wd.global_magnetic (coil_global ok clear μ b)
  have low := lower ⟨l*c,mul_pos pl pc,g₁,g₂⟩
  have flux : WallL2.AtFlux i o Ψ v.F v.G
      (volumeField μ (totalCurrent m ρ b) + v.correction.Y) W C :=
    WallL2.AtTests.flux (WallL2.actual_tests wd low) wd.ref wd.wall
    (wd.reg.smooth.of_le (by norm_num)) wd.reg.invert
  have lin := WallLinear.dynamic wd hp (qh.trans pq) qh
  refine ⟨pos,dis,fun k => (clear k).2.2.mono_right (u.inside.trans interior_subset),
    b,pv,_,_,_,_,_,v,eq,spatial_family pos ok clear dis nz.2.1 pv bal,
    bal,mer,zero,g₁,g₂,fr₁,fr₂,strong,?_,coreVac,full,
    axes.centered (v.dom.ci.isBounded.subset subset_closure),
    orientation,Solid.reference wd,Solid.corrected wd,wd.gap,Ψ,wd,support,
    ⟨x,y,wd.first.trans inn,wd.last.trans outer⟩,low,flux,
    wd.pressure.positiveVolumeBeta hp pq qh,lin,WallLinear.Audit.physical_group wd lin hp,
    WallLinear.Stress.stable wd hp (qh.trans pq) qh,
    fun _ _ _ _ => WallPath.physical_variation wd hp,
    coercive wd hp.le (qh.trans pq).le qh.le,Meridian.signed wd mer zero,v.finite,
    ?_,fun a χ ψ h₁ h₂ => a.finite χ ψ h₁ h₂ wd hp pq qh,WallLinear.Stress.all_sheets wd⟩
  · intro symm
    apply strong.not_axisymmetric
    intro θ x hx hr
    simp only [Pi.smul_apply,norm_smul,symm θ x hx hr]
  · refine ⟨Audit.minimum wd hp pq qh,Audit.prescribed wd hp pq qh,
      Audit.lift_free wd full hp pq qh,?_⟩
    intro f g Y X Φ T w z
    exact ⟨Audit.free_independent wd full w z,fun _ => Audit.free_transfer wd w z full⟩

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
