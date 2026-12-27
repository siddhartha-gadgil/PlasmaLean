/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphReferenceCoils
public import PlasmaLean.Design.CircularMovingGraphCurrentPersistence
public import PlasmaLean.Design.CircularMovingGraphCurrentExterior
public import PlasmaLean.Design.CircularMovingGraphCompactMotion
public import PlasmaLean.Design.CircularMovingGraphReferenceExistence
public import PlasmaLean.Design.CircularMovingGraphReferenceExterior

/-! # Existence of two-interface pressure equilibria with finite winding tubes -/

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

/-- Winding choices available after the reference pair is fixed. -/
abbrev WindingSupply (μ p q τ l : ℝ) (i o : CurvedFace) : Prop :=
  ∃ (K : Set Space) (I : Space → Space), IsCompact K ∧
    closure (core o.R o.z) ⊆ interior K ∧
    (∀ x ∈ K, Metric.infDist x mirrorAxis < 1) ∧
    (∃ O : Set Space, K ⊆ O ∧ VacuumField O I) ∧
    ∀ [CompactSpace ↥K] (n : ℕ) (W : Set ((SurfacePair × ℝ) × Jet K n)),
      W ∈ 𝓝 (0,l • jet K n I) → ∀ E : Set TraceTuple, NearTraces i o E →
      ∀ Z : Set Space, IsClosed Z → Disjoint Z (range i.toTestFace.map) →
        Disjoint Z (range o.toTestFace.map) →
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
              Stress.Equilibrium Cᶜ μ (v.pressure p q) (v.field (volumeField μ J))

/-- The irrational tori refer to the limiting reference field. The shell
circulation estimate holds on the realized inner surface. -/
theorem coil_equilibrium_exists_narrow {C : CurvedFace → CurvedFace → ℝ → Prop}
    (hc : ByNarrowing C) (μ p q τ M : ℝ) (hp : 0 < μ) (pq : q < p)
    (qh : 0 < q) (pt : 0 < τ) :
    ∃ l : ℝ, 0 < l ∧ M < l ∧ ∃ i o U V D, ReferenceStack i o l μ p q U V D ∧
      C i o l ∧ ReferenceInterior i o l μ τ ∧
      WindingSupply μ p q τ l i o := by
  obtain ⟨l,pl,big,i,o,U,V,D,r,ctrl,selected,extra⟩ :=
    reference_stack_narrow hc μ p q τ M 1 hp pq qh pt one_pos
  obtain ⟨K,H,I,a,s,O,cp,inside,ch,ma,base,vh,ho,out,cs,radius,thin,sc,vac,inc⟩ :=
    reference_exterior o r.oo r.po r.thin (r.unscaled_vac pl)
      (r.dom.outside.trans inter_subset_right) (r.unscaled_period pl) ctrl
  refine ⟨l,pl,big,i,o,U,V,D,r,selected,extra,K,I,cp,inside,
    fun x hx => thin x (subset_closure (inc hx)),⟨O,inc.trans (subset_closure.trans sc),vac⟩,?_⟩
  intro inst n W nw E near Z cz zi zo
  let P : Set TraceTuple := {x | ∀ (T : Map3) (G : Space → Space),
    T = i.chart (synthesis 19 x.1.1) →
    (∀ q, G (T q) = l • evaluated x.2.2.1 q) →
    ∀ v, |Stress.meridional T G v / μ| ∈ Ioo 0 τ}
  have good : NearTraces i o (E ∩ P) := by
    intro A B C D ha hb hc hd
    apply inter_mem (near A B C D ha hb hc hd)
    exact current_persistence i r.pi (x₀ := ((0,A,B,C,D) : TraceTuple))
      (H := fun x => x.1.1) (B := fun x => x.2.2.1)
      continuousAt_fst.fst continuousAt_snd.snd.fst rfl hb extra.1
  have motion := r.graph_motion cz zi zo
  have cancel := exterior_cancellation o r.oo r.po r.dom.co r.thin inside
  let f := fun w : (SurfacePair × ℝ) × Jet K n => w.1.1
  have ct : Tendsto f (𝓝 (0,l • jet K n I)) (𝓝 0) := continuous_fst.fst.tendsto _
  have both := ct.eventually (motion.and ((continuous_snd.tendsto (0 : SurfacePair)).eventually cancel))
  obtain ⟨N,m,ok,go⟩ := r.realize hp pl inside ch a ma base vh ho s out cs radius thin sc vac inc
    (inter_mem nw both) good
  refine ⟨N,m,ok,?_⟩
  filter_upwards [go] with ρ h
  obtain ⟨clear,dis,b,x,y,t,z,w,dens,nz,pv,bnd,cp',away,supp,vac',eq,A,B,C,F,⟨e,pr⟩,
    ji,jo,v,inn,outer,bal⟩ := h
  obtain ⟨nw',⟨Ψ,reg,fixed,axis,fi,fo⟩,zero⟩ := w
  have i' (u) : Ψ (i.toTestFace.map u) = Forms.torusMap v.R v.z u := by rw [inn]; exact fi u
  have o' (u) : Ψ (o.toTestFace.map u) = Forms.torusMap v.S v.w u := by rw [outer]; exact fo u
  exact ⟨clear,dis,b,x,y,t,z,nw',dens,nz,pv,bnd,cp',away,supp,vac',eq,A,B,C,F,e,
    ji,jo,v,inn,outer,pr _ _ inn v.trace₂,
    zero v.dom.outer outer (vac'.mono isOpen_interior (interior_subset.trans away)) v.correction,
    ⟨Ψ,reg,fixed,axis,i',o',(carry_graph_core i Ψ axis i').1,(carry_graph_core o Ψ axis o').1⟩,bal⟩

/-- The irrational tori refer to the limiting reference field. The shell
circulation estimate holds on the realized inner surface. -/
theorem coil_equilibrium_exists (μ p q τ M : ℝ) (hp : 0 < μ) (pq : q < p)
    (qh : 0 < q) (pt : 0 < τ) :
    ∃ l : ℝ, 0 < l ∧ M < l ∧ ∃ i o U V D, ReferenceStack i o l μ p q U V D ∧
      ReferenceInterior i o l μ τ ∧
      WindingSupply μ p q τ l i o := by
  obtain ⟨l,pl,big,i,o,U,V,D,r,_,a,b⟩ :=
    coil_equilibrium_exists_narrow ByNarrowing.trivial μ p q τ M hp pq qh pt
  exact ⟨l,pl,big,i,o,U,V,D,r,a,b⟩

end Persist.GraphMetric
end PlasmaLean.Circular.Construction.Flow
