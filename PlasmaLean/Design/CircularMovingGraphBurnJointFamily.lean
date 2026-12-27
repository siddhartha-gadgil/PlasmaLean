/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphBurnCoil

/-! # A hook for additional properties of the corrected weak-equilibrium witness -/
@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow
open Set Filter Topology Fields MeasureTheory Real
open scoped Interval
open PolynomialField Vacuum Design.RationalStellarator Real Rotation
open Harmonic Axis Control Forms Contract CircleEquation
open PlasmaLean.Circular.CoilControl.Newton

namespace Persist.GraphMetric

open PhaseData Frequency CoilControl CoilControl.SmoothBoundary
open CurvedFace
open scoped RealInnerProductSpace
open AmbientShift
open scoped ContDiff

open Metric


open Frequency



open Stress Fields.CylAlgebra

open TraceProduct

/-- A requirement evaluated at the actual corrected trace and the winding field. -/
abbrev CoilRequirement := ∀ {K : Set Space} {l : ℝ} {j : Jet K 0}
    {A B D E : AnglePoint → Space}, TraceVacuum l j A B D E → (Space → Space) → Prop

/-- Extra information available before forgetting the pressure equations. -/
def AtPressure (μ p q : ℝ) : CoilRequirement :=
  fun {K} {l} {j} {A B D E} v H =>
    0 < l ∧ circle 0 ∈ core v.R v.z ∧
    (∃ Ω, VacuumField Ω H ∧ K ⊆ Ω ∧ j = jet K 0 H) ∧
    (∀ r, ‖B r‖^2 - ‖A r‖^2 = 2*(μ*(p-q)/l^2)) ∧
    (∀ r, ‖E r‖^2 - ‖D r‖^2 = 2*(μ*(q-0)/l^2))

/-- The full conclusion of coil_equilibrium_weak with an additional requirement
on the same witness and explicit positivity of each selected thickness. -/
def WeakCoilFamily (μ p q τ : ℝ) (extra : CoilRequirement) : Prop :=
    ∃ (l : ℝ) (P : Poly) (u₁ u₂ : InteriorSeed P) (K : Set Space), 0 < l ∧
      IsHarmonic P ∧ Seed.Fits P ∧ IsCompact K ∧
      ∃ i o : CurvedFace, (∃ U V D, ReferenceStack i o l μ p q U V D) ∧
      Disjoint (range i.toTestFace.map) (range o.toTestFace.map) ∧
      ∃ c : ℝ, 0 < c ∧ ∃ (N : ℕ) (m : Fin N → Mount), (∀ i, LoopOK K (m i).line) ∧
        ∀ᶠ ρ : ℝ in 𝓝[>] 0, ∃ amps : Fin N → ℝ,
          let J := totalCurrent m ρ amps
          let C := ⋃ i, (m i).tube ρ
          0 < ρ ∧ 0 < N ∧ 0 < volume (Function.support J) ∧
          ∃ (j : Jet K 0) (A B D F : AnglePoint → Space) (v : TraceVacuum l j A B D F),
            j = jet K 0 (volumeField μ J) ∧ TraceGap A B c ∧ TraceGap D F c ∧
            TraceGap (v.F ∘ Forms.torusMap v.R v.z) (v.G ∘ Forms.torusMap v.R v.z) (l*c) ∧
            TraceGap (v.G ∘ Forms.torusMap v.S v.w)
              ((volumeField μ J + v.correction.Y) ∘ Forms.torusMap v.S v.w) (l*c) ∧
            FluxFrame (Forms.torusMap v.R v.z)
              (v.F ∘ Forms.torusMap v.R v.z) (v.G ∘ Forms.torusMap v.R v.z) ∧
            FluxFrame (Forms.torusMap v.S v.w) (v.G ∘ Forms.torusMap v.S v.w)
              ((volumeField μ J + v.correction.Y) ∘ Forms.torusMap v.S v.w) ∧
            (∃ Ψ : Space ≃ₜ Space, RegularMove Ψ ∧
              (∃ R : ℝ, EqOn Ψ id (Metric.ball (0 : Space) R)ᶜ) ∧ Ψ (circle 0) = circle 0 ∧
              (∀ u, Ψ (i.toTestFace.map u) = Forms.torusMap v.R v.z u) ∧
              (∀ u, Ψ (o.toTestFace.map u) = Forms.torusMap v.S v.w u) ∧
              Ψ '' core i.R i.z = core v.R v.z ∧ Ψ '' core o.R o.z = core v.S v.w ∧
              ExteriorResponse v (volumeField μ J) (movedNormal Ψ i) (movedNormal Ψ o) μ p q ∧
              IdealHigh v (volumeField μ J) (movedNormal Ψ i) (movedNormal Ψ o) μ p q ∧
              (∃ Λ : ℝ, 0 < Λ ∧
                Dilation.Lower v (volumeField μ J) (movedNormal Ψ i) (movedNormal Ψ o) μ p q Λ ∧
                Dilation.Control v (volumeField μ J) (movedNormal Ψ i) (movedNormal Ψ o) μ p q Λ) ∧
              ∃ (hc : ContinuousOn (volumeField μ J) K) (L : Finset FaceMode),
                WeakEvolution v (volumeField μ J) (movedNormal Ψ i) (movedNormal Ψ o) μ p q hc ∧
                Dilation.Galerkin v (volumeField μ J) (movedNormal Ψ i) (movedNormal Ψ o) μ p q hc ∧
                ∀ γ : ℝ, 0 ≤ γ → ExactReduction v (volumeField μ J)
                  (movedNormal Ψ i) (movedNormal Ψ o) μ γ p q hc L) ∧
            let X := v.field (volumeField μ J)
            let U := core v.R v.z
            Stress.Equilibrium Cᶜ μ (v.pressure p q) X ∧
            (∀ φ, |Stress.meridional (Forms.torusMap v.R v.z) v.G φ / μ| ∈ Ioo 0 τ) ∧
            Stress.ZeroPeriod (Forms.torusMap v.S v.w) (volumeField μ J + v.correction.Y) ∧
            CoreStrength U (l⁻¹ • X) ∧
            u₁.ProtectedPair u₂ X U ∧ u₁.PulsePair u₂ X U ∧ u₁.SpatialPair u₂ X U ∧
            VacuumField U X ∧
            (∀ K' : Set Space, IsCompact K' → K' ⊆ U → Flights.Window X K' ∧ Flights.ThermalWindow X K') ∧
            SpatialFamily m ρ μ amps K (v.pressure p q) X ∧
            extra v (volumeField μ J)

/-- Once the reference and the protected compact region are fixed, an
open requirement on the two graphs and four normalized traces suffices.
The tolerance may depend on both gaps and on the reference fields. -/
def ByTracing (μ p q : ℝ) (C : CurvedFace → CurvedFace → ℝ → Prop)
    (req : CoilRequirement) : Prop :=
  ∀ {i o : CurvedFace} {l : ℝ} {U V D K : Set Space}, 0 < l →
    ReferenceStack i o l μ p q U V D → C i o l → IsCompact K →
    closure (core o.R o.z) ⊆ interior K →
    ∃ E : Set TraceTuple, NearTraces i o E ∧
    ∀ {j : Jet K 0} {x y : ScalarModes} {A B G F : VectorModes}
      (v : TraceVacuum l j (evaluated A) (evaluated B) (evaluated G) (evaluated F))
      (H : Space → Space),
      ((x,y),A,B,G,F) ∈ E →
      Forms.torusMap v.R v.z = i.chart (synthesis 19 x) →
      Forms.torusMap v.S v.w = o.chart (synthesis 19 y) →
      AtPressure μ p q v H → req v H

theorem ByTracing.and_pressure {μ p q : ℝ} {C : CurvedFace → CurvedFace → ℝ → Prop}
    {req extra : CoilRequirement} (h : ByTracing μ p q C req)
    (derive : ∀ {K : Set Space} {l : ℝ} {j : Jet K 0} {A B D E : AnglePoint → Space}
      (v : TraceVacuum l j A B D E) (H : Space → Space),
      AtPressure μ p q v H → extra v H) :
    ByTracing μ p q C (fun v H => req v H ∧ extra v H) := by
  intro i o l U V D K pl r c cp inside
  obtain ⟨E,near,ok⟩ := h pl r c cp inside
  refine ⟨E,near,?_⟩
  intro j x y A B G F v H e xi yo p
  exact ⟨ok v H e xi yo p,derive v H p⟩

/-- Satisfy the neighbourhood requirement first and then impose trace
accuracy without losing any part of the weak coil theorem. -/
theorem coil_weak_select (μ p q τ : ℝ) (hp : 0 < μ) (pq : q < p)
    (qh : 0 < q) (pt : 0 < τ) {C : CurvedFace → CurvedFace → ℝ → Prop}
    (hc : ByNarrowing C) {req : CoilRequirement} (hd : ByTracing μ p q C req) :
    WeakCoilFamily μ p q τ req := by
  obtain ⟨l,pl,_,i,o,U,V,D,r,selected,extra,P,hx,hh,fit,H,u₁,u₂,r₁,r₂,ch,sh,s₁,s₂,sep,inc,nest,
    strict,out,pr,ri,ps,so,K,I,cp,inside,thin,vac,go⟩ :=
    coil_equilibrium_pulse_narrow hc μ p q τ 0 hp pq qh pt
  let _ : CompactSpace ↥K := isCompact_iff_compactSpace.mp cp
  obtain ⟨c,pc,near⟩ := near_trace_gap i o
  obtain ⟨E,close,derive⟩ := hd pl r selected cp inside
  have both : NearTraces i o ({t : TraceTuple |
      TraceGap (evaluated t.2.1) (evaluated t.2.2.1) c ∧
      TraceGap (evaluated t.2.2.2.1) (evaluated t.2.2.2.2) c} ∩ E) :=
    fun A B G F a b g f => inter_mem (near A B G F a b g f) (close A B G F a b g f)
  have off : Disjoint (range i.toTestFace.map) (range o.toTestFace.map) := by
    have h : range i.toTestFace.map ⊆ closure (core i.R i.z) := by
      rw [i.closure_core_eq r.oi]
      exact subset_union_right
    exact disjoint_left.mpr fun _ m => pathComponentIn_subset (r.nest (h m))
  have faces : IsCompact (range i.toTestFace.map ∪ range o.toTestFace.map) :=
    i.emb.periodicTorus.isCompact_range_torusMap.union o.emb.periodicTorus.isCompact_range_torusMap
  obtain ⟨R,_,ball⟩ := faces.isBounded.subset_ball_lt 0 0
  obtain ⟨N,m,ok,coils⟩ := go 0 univ univ_mem _ both (Metric.ball 0 R)ᶜ isOpen_ball.isClosed_compl
    (disjoint_left.mpr fun _ h g => h (ball (.inl g)))
    (disjoint_left.mpr fun _ h g => h (ball (.inr g))) ∅ isCompact_empty (empty_subset _) 0 1 one_pos
  refine ⟨l,P,u₁,u₂,K,pl,hh,fit,cp,i,o,⟨U,V,D,r⟩,off,c,pc,N,m,ok,?_⟩
  filter_upwards [coils,self_mem_nhdsWithin] with ρ h pos
  obtain ⟨clear,dis,b,x,y,t,z,w,dens,nz,pv,bnd,cp',away,supp,vac',eq,A,B,G,F,⟨e,trace⟩,
    ji,jo,v,inn,outer,mer,zero,moved,sc,vf,acc,d₁,d₂,f₁,f₂,ctr,flow,strong,pair,_,_,bal⟩ := h
  have coreVac := v.vacuum_field_core (volumeField μ (totalCurrent m ρ b)) vf
  obtain ⟨g₁,g₂⟩ := physical_gaps v pl e.1 e.2 vac' away eq
  obtain ⟨fr₁,fr₂⟩ := moved_frames i o r.pi r.po v inn outer pl pc e.1 e.2 vac' away eq
  obtain ⟨Ψ,reg,fixed,axis,mi,mo,ei,eo⟩ := moved
  have ci : circle 0 ∈ core i.R i.z := by
    rw [← ei,← axis] at ctr
    obtain ⟨a,ha,eq⟩ := ctr
    exact Ψ.injective eq ▸ ha
  obtain ⟨Λ,plam,lower⟩ := action_lower v reg r ci mi mo ei eo fixed off vac' away fr₁ fr₂
    hp (qh.trans pq).le qh.le
  have high := ideal_high_moved v reg r ci mi mo ei eo fixed off vac' away fr₁ fr₂
    hp (qh.trans pq).le qh.le
  obtain ⟨L,C₀,_,bound⟩ := action_garding v reg r ci mi mo ei eo fixed off vac' away fr₁ fr₂
    hp (qh.trans pq).le qh.le
  obtain ⟨cj,cl⟩ := moved_jumps v reg mi mo vac' away
  have hc := vac'.contDiffOn.continuousOn.mono away
  have resp : ExteriorResponse v (volumeField μ (totalCurrent m ρ b))
      (movedNormal Ψ i) (movedNormal Ψ o) μ p q := by
    intro k W cw po
    obtain ⟨Y,t⟩ := exterior_frozen v reg r ci mo eo vac' away eq cw po
    obtain ⟨Z,z,minimal⟩ := t.reduce
    exact ⟨Z,z,fun Y e h V γ => minimal Y e _ _ h V W μ γ p q hp⟩
  exact ⟨b,pos,nz.1,pv,_,_,_,_,_,v,eq,e.1,e.2,g₁,g₂,fr₁,fr₂,⟨Ψ,reg,⟨R,fixed⟩,axis,mi,mo,ei,eo,resp,high,
      ⟨Λ,plam,lower,Dilation.control v _ _ _ μ p q plam.le lower⟩,
      hc,L,weak_evolution v reg r ci mi mo ei eo fixed off vac' away fr₁ fr₂
        hp (qh.trans pq).le qh.le hc,
      Dilation.galerkin v _ _ _ μ p q hc
        (fun _ _ => arbitrary_height v reg r ci mi mo eo vac' away eq hc)
        (fun _ pl => Dilation.kinetic_trace_moved v _ _ _ hc pl r.oi r.oo mi mo ei eo)
        cj cl,fun γ hγ => exact_reduction v _ _ _ μ γ p q hc L cj cl (bound γ hγ)⟩,
    bal,mer,zero,strong,pair.protected_pair coreVac,pair,pair.spatial,coreVac,
    fun _ cp' sub => ⟨Flights.window coreVac cp' sub,Flights.thermal_window (Flights.interior_window coreVac cp' sub)⟩,spatial_family pos ok clear dis nz.2.1 pv bal,
    derive v _ trace inn outer ⟨pl,ctr,⟨_,vac',away,eq⟩,ji,jo⟩⟩

/-- Keep any consequence of the two pressure equations through the weak
evolution construction. This retains the full regular move and both tori. -/
theorem coil_weak_extend (μ p q τ : ℝ) (hp : 0 < μ) (pq : q < p)
    (qh : 0 < q) (pt : 0 < τ) (req : CoilRequirement)
    (derive : ∀ {K : Set Space} {l : ℝ} {j : Jet K 0} {A B D E : AnglePoint → Space}
      (v : TraceVacuum l j A B D E) (H : Space → Space),
      AtPressure μ p q v H → req v H) :
    WeakCoilFamily μ p q τ req := by
  apply coil_weak_select μ p q τ hp pq qh pt ByNarrowing.trivial
  intro i o l U V D K _ _ _ _ _
  refine ⟨univ,fun _ _ _ _ _ _ _ _ => univ_mem,?_⟩
  intro j x y A B G F v H _ _ _ p
  exact derive v H p

end Persist.GraphMetric
end PlasmaLean.Circular.Construction.Flow
