/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphReferenceCoils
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

/-- The tori and meridional bound in ReferenceInterior refer to the limiting
reference field. The winding-tube conclusion gives the realized equilibrium. -/
theorem coil_equilibrium_exists (μ p q τ M : ℝ) (hp : 0 < μ) (pq : q < p)
    (qh : 0 < q) (pt : 0 < τ) :
    ∃ l : ℝ, 0 < l ∧ M < l ∧ ∃ i o U V D, ReferenceStack i o l μ p q U V D ∧
      ReferenceInterior i o l μ τ ∧
      ∃ (K : Set Space) (I : Space → Space), IsCompact K ∧
        closure (core o.R o.z) ⊆ interior K ∧
        (∀ x ∈ K, Metric.infDist x mirrorAxis < 1) ∧
        (∃ O : Set Space, K ⊆ O ∧ VacuumField O I) ∧
        ∀ [CompactSpace ↥K] (n : ℕ) (W : Set ((SurfacePair × ℝ) × Jet K n)),
          W ∈ 𝓝 (0,l • jet K n I) →
          ∃ (N : ℕ) (m : Fin N → Mount), (∀ i, LoopOK K (m i).line) ∧
            ∀ᶠ ρ : ℝ in 𝓝[>] 0, (∀ i, (m i).Clear K ρ) ∧
              Pairwise (fun i j => Disjoint ((m i).tube ρ) ((m j).tube ρ)) ∧
              ∃ (amps : Fin N → ℝ) (x₁ : ScalarModes) (x₂ : ScalarModes) (s : ℝ) (z : loopSpan K n μ),
                (((x₁,x₂),s),z.val) ∈ W ∧
                (∀ i, (∫ p in Metric.closedBall (0 : DiskPoint) ρ, (m i).density ρ (amps i) p) = amps i) ∧
                BoundedWinding μ (totalCurrent m ρ amps) ∧
                let C := ⋃ i, (m i).tube ρ
                let J := totalCurrent m ρ amps
                IsCompact C ∧ K ⊆ Cᶜ ∧ (∀ x ∉ C, J x = 0) ∧ VacuumField Cᶜ (volumeField μ J) ∧
                (z : Jet K n) = jet K n (volumeField μ J) ∧
                ∃ (A B D E : Plane → Space) (v : TraceVacuum l (z : Jet K n) A B D E),
                  Forms.torusMap v.R v.z = i.chart (synthesis 19 x₁) ∧
                  Forms.torusMap v.S v.w = o.chart (synthesis 19 x₂) ∧
                  Stress.Equilibrium Cᶜ μ (v.pressure p q) (v.field (volumeField μ J)) := by
  obtain ⟨l,pl,big,i,o,U,V,D,r,ctrl,extra⟩ :=
    reference_stack μ p q τ M 1 hp pq qh pt one_pos
  obtain ⟨K,H,I,a,s,O,cp,inside,ch,ma,base,vh,ho,out,cs,radius,thin,sc,vac,inc⟩ :=
    reference_exterior o r.oo r.po r.thin (r.unscaled_vac pl)
      (r.dom.outside.trans inter_subset_right) (r.unscaled_period pl) ctrl
  refine ⟨l,pl,big,i,o,U,V,D,r,extra,K,I,cp,inside,
    fun x hx => thin x (subset_closure (inc hx)),⟨O,inc.trans (subset_closure.trans sc),vac⟩,?_⟩
  intro inst n W nw
  exact r.realize hp pl inside ch a ma base vh ho s out cs radius thin sc vac inc nw

end Persist.GraphMetric
end PlasmaLean.Circular.Construction.Flow
