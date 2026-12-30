/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphAuditPeriodIntrinsic
public import PlasmaLean.Design.CircularMovingGraphAuditNormalSolution

/-! # The coil equilibrium uses precisely the four differentiable trace maps -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
open PolynomialField Vacuum Design.RationalStellarator Real Rotation
open Set Metric Harmonic Axis Fields CoilControl PhaseData SmoothBoundary
open Filter Topology MeasureTheory
open scoped RealInnerProductSpace Classical Topology

open PlasmaLean.Circular.Construction.Flow.Persist
open Stress Fields.QSRank SmoothBoundary Forms Control Newtonian
open InnerProductSpace Module Frequency CurvedFace
open scoped ContDiff Convolution
namespace PeriodAudit
open CoilControl.Newton TraceAudit ShapeAudit ShapeDerivative TraceProduct
variable {i o : CurvedFace} {K : Set Space} [CompactSpace ↥K] {n : ℕ} {μ : ℝ}
    {l p q : ℝ} {j : loopSpan K n μ}

open CircleAudit AmbientShift
variable {U V L T Z : Set Space} {F G H I : Space → Space}
    {D : SurfacePair →ₗ[ℝ] (Space → Space)} {η I₀ τ : ℝ}

/-- The actual finite-coil solution realizes all four traces of the same
normal-graph construction. Its outer representative can be taken to be the
specified finite-energy correction `R.h`. -/
theorem Realization.Matches.solution {h : X K} {d : Data i o h}
    {w : Parameter K} {σ ζ : ℝ} {Ω : Set Space} {Y : Space → Space}
    {R : Realization i o l μ p q η I₀ σ ζ L T Ω D i.X Y w.1.1 w.1.2}
    (a : R.Matches K i.Y (d.A w) (d.B w) (d.C w) (d.E w))
    (vals : ∀ y : K, w.2.val y = Y y) :
    d.Solution D l w R.Φ R.P R.Q := by
  have same (z) : (value w.2 + R.h.Y) (movedPoint R.Φ o z) =
      (Y + R.h.Y) (movedPoint R.Φ o z) := by
    let y : ↥K := ⟨movedPoint R.Φ o z,a.edge (mem_range_self z)⟩
    have eq := vals y
    rw [← value_at] at eq
    exact congrArg (fun b => b + R.h.Y (movedPoint R.Φ o z)) eq
  refine ⟨R.moving.named,R.moving.regular,a.inside,a.coreC,a.shellC,a.coreV,a.shellV,
    a.first,a.middle,a.inner,a.annulus₁,a.annulus₂,a.tangent₀,a.tangent₁,a.tangent₂,
    R.h,R.finite,((value_vacuum w.2).contDiffOn.of_le (by norm_num)).add R.h.cy.contDiffOn,
    fun z => (same z).trans (a.exterior z),?_⟩
  intro z
  rw [same]
  exact a.tangent₃ z

/-- One tuple of currents, scalar, heights, lift and three fields works
simultaneously in the normal-graph and the Neumann assertions. -/
theorem Coils.solutions {h : X K} {d : Data i o h}
    {ζ : ℝ} {W : Set (Parameter K)}
    (c : Coils d l μ p q η τ I₀ ζ T L D H W) :
    Aligned i o ζ ∧ ∃ (N : ℕ) (m : Fin N → Mount), (∀ i, LoopOK K (m i).line) ∧
      ∀ᶠ ρ : ℝ in 𝓝[>] 0, (∀ i, (m i).Clear K ρ) ∧
        Pairwise (fun a b => Disjoint ((m a).tube ρ) ((m b).tube ρ)) ∧
        ∃ (amps : Fin N → ℝ) (w : Parameter K), w ∈ W ∧
          d.models l D L i.X i.Y H w ∧ d.pressure l μ p q w = 0 ∧ Hardware m ρ amps μ w.2 ∧
          |(1+w.1.2)*I₀| ∈ Ioo 0 τ ∧
          ∃ R : Realization i o l μ p q η I₀ 1 ζ L T (⋃ r, (m r).tube ρ)ᶜ D
            i.X (volumeField μ (totalCurrent m ρ amps)) w.1.1 w.1.2,
            R.Matches K i.Y (d.A w) (d.B w) (d.C w) (d.E w) ∧
            d.Solution D l w R.Φ R.P R.Q := by
  obtain ⟨align,N,m,ok,run⟩ := c
  refine ⟨align,N,m,ok,?_⟩
  filter_upwards [run] with ρ h
  obtain ⟨clear,pair,amps,w,inside,models,zero,hw,allow,R,ag⟩ := h
  have ⟨_,_,_,_,_,_,_,_,vals⟩ := hw
  exact ⟨clear,pair,amps,w,inside,models,zero,hw,allow,R,ag,ag.solution vals⟩

end PeriodAudit

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
