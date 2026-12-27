/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphCoilExistence
public import PlasmaLean.Design.CircularMovingGraphInteriorTori
public import PlasmaLean.Design.CircularMovingGraphCoreStrength
public import PlasmaLean.Design.CircularMovingGraphInteriorSuspend
public import PlasmaLean.Design.CircularMovingGraphCoreFlow
public import PlasmaLean.Design.CircularMovingGraphCoreAccuracy

/-! # Two disjoint irrational magnetic tori in the realized core -/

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

/-- The piecewise equilibrium field admits two disjoint embedded analytic
magnetic tori with prescribed reference rotations in its open core. -/
theorem coil_equilibrium_tori (μ p q τ M : ℝ) (hp : 0 < μ) (pq : q < p)
    (qh : 0 < q) (pt : 0 < τ) :
    ∃ l : ℝ, 0 < l ∧ M < l ∧ ∃ i o U V D, ReferenceStack i o l μ p q U V D ∧
      ReferenceInterior i o l μ τ ∧
      ∃ P : Poly, i.X = target P ∧ IsHarmonic P ∧ Seed.Fits P ∧
      ∃ (H : Set Space) (u₁ u₂ : InteriorSeed P) (r₁ r₂ : ℝ),
        IsCompact H ∧ H ⊆ core i.R i.z ∧ u₁.collar ⊆ H ∧ u₂.collar ⊆ H ∧
        Disjoint u₁.collar u₂.collar ∧ u₁.collar ⊆ core u₂.R u₂.z ∧
        closure (core u₁.R u₁.z) ⊆ core u₂.R u₂.z ∧ core u₁.R u₁.z ⊂ core u₂.R u₂.z ∧
      closure (core u₂.R u₂.z) ⊆ H ∧ 0 < r₁ ∧ r₁ ≤ u₁.r ∧ 0 < r₂ ∧ r₂ ≤ u₂.r ∧
      ∃ (K : Set Space) (I : Space → Space), IsCompact K ∧
        closure (core o.R o.z) ⊆ interior K ∧
        (∀ x ∈ K, Metric.infDist x mirrorAxis < 1) ∧
        (∃ O : Set Space, K ⊆ O ∧ VacuumField O I) ∧
        ∀ [CompactSpace ↥K] (n : ℕ) (W : Set ((SurfacePair × ℝ) × Jet K n)),
          W ∈ 𝓝 (0,l • jet K n I) → ∀ E : Set TraceTuple, NearTraces i o E →
          ∀ Z : Set Space, IsClosed Z → Disjoint Z (range i.toTestFace.map) →
            Disjoint Z (range o.toTestFace.map) →
          ∀ S : Set Space, IsCompact S → S ⊆ core i.R i.z →
          ∀ (k : ℕ) (ε : ℝ), 0 < ε →
          ∃ (N : ℕ) (m : Fin N → Mount), (∀ i, LoopOK K (m i).line) ∧
            ∀ᶠ ρ : ℝ in 𝓝[>] 0, (∀ i, (m i).Clear K ρ) ∧
              Pairwise (fun i j => Disjoint ((m i).tube ρ) ((m j).tube ρ)) ∧
              ∃ (amps : Fin N → ℝ) (x₁ : ScalarModes) (x₂ : ScalarModes) (s : ℝ) (z : loopSpan K n μ),
                (((x₁,x₂),s),z.val) ∈ W ∧
                (∀ i, (∫ p in Metric.closedBall (0 : DiskPoint) ρ, (m i).density ρ (amps i) p) = amps i) ∧
                (0 < N ∧ amps ≠ 0 ∧ totalCurrent m ρ amps ≠ 0) ∧
                (0 < volume (Function.support (totalCurrent m ρ amps))) ∧
                BoundedWinding μ (totalCurrent m ρ amps) ∧
                let C := ⋃ i, (m i).tube ρ
                let J := totalCurrent m ρ amps
                IsCompact C ∧ K ⊆ Cᶜ ∧ (∀ x ∉ C, J x = 0) ∧ VacuumField Cᶜ (volumeField μ J) ∧
                (z : Jet K n) = jet K n (volumeField μ J) ∧
                ∃ A B D F : VectorModes, ((x₁,x₂),A,B,D,F) ∈ E ∧
                  (∀ r, ‖evaluated B r‖^2 - ‖evaluated A r‖^2 = 2*(μ*(p-q)/l^2)) ∧
                  (∀ r, ‖evaluated F r‖^2 - ‖evaluated D r‖^2 = 2*(μ*(q-0)/l^2)) ∧
                  ∃ v : TraceVacuum l (z : Jet K n) (evaluated A) (evaluated B) (evaluated D) (evaluated F),
                  Forms.torusMap v.R v.z = i.chart (synthesis 19 x₁) ∧
                  Forms.torusMap v.S v.w = o.chart (synthesis 19 x₂) ∧
                  (∀ φ, |Stress.meridional (Forms.torusMap v.R v.z) v.G φ / μ| ∈ Ioo 0 τ) ∧
                  Stress.ZeroPeriod (Forms.torusMap v.S v.w) (volumeField μ J + v.correction.Y) ∧
                  (∃ Ψ : Space ≃ₜ Space, RegularMove Ψ ∧ EqOn Ψ id Z ∧ Ψ (circle 0) = circle 0 ∧
                    (∀ u, Ψ (i.toTestFace.map u) = Forms.torusMap v.R v.z u) ∧
                    (∀ u, Ψ (o.toTestFace.map u) = Forms.torusMap v.S v.w u) ∧
                    Ψ '' core i.R i.z = core v.R v.z ∧ Ψ '' core o.R o.z = core v.S v.w) ∧
                  S ∪ H ⊆ core v.R v.z ∧
                  VacuumField (core v.R v.z) v.F ∧
                  InteriorAccuracy (l • target P) v.F (S ∪ H) k ε ∧
                  u₁.Dynamics (l⁻¹ • v.F) ∧ u₂.Dynamics (l⁻¹ • v.F) ∧
                  u₁.Hits (l⁻¹ • v.F) r₁ ∧ u₂.Hits (l⁻¹ • v.F) r₂ ∧
                  circle 0 ∈ core v.R v.z ∧
                  (∀ x ∈ core v.R v.z,
                    (∃! γ : ℝ → Space, γ 0 = x ∧ IsFieldLine (v.field (volumeField μ J)) γ) ∧
                    ∀ γ, γ 0 = x → IsFieldLine (v.field (volumeField μ J)) γ →
                      ∀ t, γ t ∈ core v.R v.z) ∧
                  CoreStrength (core v.R v.z) (l⁻¹ • v.field (volumeField μ J)) ∧
                  (∃ R z S w, u₁.RealizedTorus (v.field (volumeField μ J)) R z ∧
                    u₂.RealizedTorus (v.field (volumeField μ J)) S w ∧
                    Disjoint (range (Forms.torusMap R z)) (range (Forms.torusMap S w)) ∧
                    range (Forms.torusMap R z) ⊆ core v.R v.z ∧
                    range (Forms.torusMap S w) ⊆ core v.R v.z) ∧
                  Stress.Equilibrium Cᶜ μ (v.pressure p q) (v.field (volumeField μ J)) := by
  obtain ⟨l,pl,big,i,o,U,V,D,r,extra,K,I,cp,inside,thin,vac,go⟩ :=
    coil_equilibrium_exists μ p q τ M hp pq qh pt
  obtain ⟨P,hx,hh,fit,sm,a,pa,sub⟩ := extra.2.1
  obtain ⟨H,u₁,u₂,r₁,r₂,δ,ch,sh,ax,s₁,s₂,sep,inc,nest,strict,out,pr,ri,ps,so,pδ,dyn⟩ :=
    interior_tori sm hh fit pa pl sub
  refine ⟨l,pl,big,i,o,U,V,D,r,extra,P,hx,hh,fit,H,u₁,u₂,r₁,r₂,ch,sh,s₁,s₂,sep,inc,nest,
    strict,out,pr,ri,ps,so,K,I,cp,inside,thin,vac,?_⟩
  intro inst n W nw E near Z cz zi zo S cs ss k ε pe
  obtain ⟨T,L,ct,st,openL,acc⟩ :=
    r.prepare_core (cs.union ch) (union_subset ss sh)
      k (lt_min pe (lt_min pδ (show 0 < l/4 by positivity)))
  have ti : Disjoint T (range i.toTestFace.map) :=
    disjoint_left.mpr fun _ h => pathComponentIn_subset (st h)
  have to' : Disjoint T (range o.toTestFace.map) :=
    disjoint_left.mpr fun _ h => pathComponentIn_subset (r.nest (subset_closure (st h)))
  have both : NearTraces i o (E ∩ L) :=
    fun _ _ _ _ a b c d => inter_mem (near _ _ _ _ a b c d) (openL _ _ _ _ a b c d)
  obtain ⟨N,m,ok,coils⟩ := go n W nw _ both (Z ∪ T) (cz.union ct.isClosed)
    (disjoint_union_left.mpr ⟨zi,ti⟩) (disjoint_union_left.mpr ⟨zo,to'⟩)
  refine ⟨N,m,ok,?_⟩
  filter_upwards [coils] with ρ h
  obtain ⟨clear,dis,b,x,y,t,z,w,dens,nz,pv,bnd,cp',away,supp,vac',eq,A,B,C,F,⟨e,ne⟩,
    ji,jo,v,inn,outer,mer,zero,⟨Ψ,reg,fixed,axis,fi,fo,mi,mo⟩,bal⟩ := h
  obtain ⟨sc,vf,h₁,h₂⟩ := acc _ ne v reg (fixed.mono subset_union_right) fi mi inn
  rw [hx] at h₁ h₂
  obtain ⟨di,do',hi,ho,⟨_,wi⟩,⟨_,wo⟩⟩ := dyn vf (subset_union_right.trans sc) (fun y m =>
    ⟨(lt_min_iff.mp (lt_min_iff.mp (h₁ y (.inr m)).1).2).1,(lt_min_iff.mp (lt_min_iff.mp (h₁ y (.inr m)).2).2).1⟩)
  refine ⟨clear,dis,b,x,y,t,z,w,dens,nz,pv,bnd,cp',away,supp,vac',eq,A,B,C,F,e,ji,jo,v,
    inn,outer,mer,zero,⟨Ψ,reg,fixed.mono subset_union_left,axis,fi,fo,mi,mo⟩,
    sc,vf,⟨?_,?_⟩,di,do',hi,ho,?_,fun _ h => v.realized_flow _ h,?_,?_,bal⟩
  · exact fun y m => ⟨(lt_min_iff.mp (h₁ y m).1).1,(lt_min_iff.mp (h₁ y m).2).1⟩
  · exact fun j hj y m => (lt_min_iff.mp (h₂ j hj y m)).1
  · rw [← mi]
    refine ⟨circle 0,sub ?_,axis⟩
    have m : circle 0 ∈ mirrorAxis := ⟨0,⟨by linarith [pi_pos],pi_pos.le⟩,rfl⟩
    simpa [infDist_zero_of_mem m] using pa
  · exact core_strength fit pl v _ (fun _ m => sc (.inr (ax m)))
      (fun y m => (lt_min_iff.mp (lt_min_iff.mp (h₁ y (.inr (ax m))).1).2).2)
  · exact u₁.realized_pair v _ u₂ pl (s₁.trans (subset_union_right.trans sc))
      (s₂.trans (subset_union_right.trans sc)) sep wi wo

end Persist.GraphMetric
end PlasmaLean.Circular.Construction.Flow
