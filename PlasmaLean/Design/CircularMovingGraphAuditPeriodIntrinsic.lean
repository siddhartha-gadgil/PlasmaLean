/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphAuditPeriodSolve
public import PlasmaLean.Design.CircularMovingGraphAuditNormalPhysical
public import PlasmaLean.Design.CircularMovingGraphAuditNormalGerm

/-! # The physical pressure equation in the space of continuous incident fields -/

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

def Hardware {N : ℕ} (m : Fin N → Mount) (ρ : ℝ) (amps : Fin N → ℝ)
    (μ : ℝ) (h : X K) : Prop :=
  (∀ i, (∫ p in Metric.closedBall (0 : DiskPoint) ρ, (m i).density ρ (amps i) p) = amps i) ∧
  (0 < N ∧ amps ≠ 0 ∧ totalCurrent m ρ amps ≠ 0) ∧
  (0 < volume (Function.support (totalCurrent m ρ amps))) ∧
  BoundedWinding μ (totalCurrent m ρ amps) ∧
  let C := ⋃ i, (m i).tube ρ
  let J := totalCurrent m ρ amps
  IsCompact C ∧ K ⊆ Cᶜ ∧ (∀ x ∉ C, J x = 0) ∧ VacuumField Cᶜ (volumeField μ J) ∧
  ∀ y : K, h.val y = volumeField μ J y

def Coils {h : X K} (d : Data i o h) (l μ p q η τ I₀ ζ : ℝ) (T L : Set Space)
    (D : SurfacePair →ₗ[ℝ] (Space → Space)) (H : Space → Space) (W : Set (Parameter K)) : Prop :=
  Aligned i o ζ ∧ ∃ (N : ℕ) (m : Fin N → Mount), (∀ i, LoopOK K (m i).line) ∧
    ∀ᶠ ρ : ℝ in 𝓝[>] 0, (∀ i, (m i).Clear K ρ) ∧
      Pairwise (fun a b => Disjoint ((m a).tube ρ) ((m b).tube ρ)) ∧
      ∃ (amps : Fin N → ℝ) (w : Parameter K), w ∈ W ∧
        d.models l D L i.X i.Y H w ∧ d.pressure l μ p q w = 0 ∧ Hardware m ρ amps μ w.2 ∧
        |(1+w.1.2)*I₀| ∈ Ioo 0 τ ∧
        ∃ R : Realization i o l μ p q η I₀ 1 ζ L T (⋃ r, (m r).tube ρ)ᶜ D
          i.X (volumeField μ (totalCurrent m ρ amps)) w.1.1 w.1.2,
          R.Matches K i.Y (d.A w) (d.B w) (d.C w) (d.E w)

theorem hardware {N : ℕ} {m : Fin N → Mount} {ρ : ℝ} {amps : Fin N → ℝ}
    (h : Tubes m ρ amps j) : Hardware m ρ amps μ (restrictJet K n μ j) := by
  obtain ⟨dens,nz,pos,bnd,cp,sub,off,vac,e⟩ := h
  refine ⟨dens,nz,pos,bnd,cp,sub,off,vac,fun y => ?_⟩
  change jetValue j.val y = _
  rw [e,jetValue_vacuum vac sub]

theorem intrinsic_coils (r : ReferenceStack i o l μ p q U V Z) (hp : 0 < μ) (pl : 0 < l)
    (b : Base i o U V K i.X i.Y H) (d : Deformation i o K L D)
    (away : circle 0 ∉ L) {v : Values i o j} {e : Data i o (restrictJet K n μ j)}
    (ev : ∀ᶠ w in 𝓝 (0,j), Realized v l D L i.X i.Y H w) (a : Linearized v l p q)
    (g : Shared v e l)
    (em : ∀ᶠ w in 𝓝 (0,restrictJet K n μ j), e.models l D L i.X i.Y H w)
    (aj : InSpan j) (nj : j.val ≠ 0)
    (s : CurvedFace) (out : s.Outward (core s.R s.z))
    (cp : IsCompact (closure (core s.R s.z))) (inc : K ⊆ core s.R s.z)
    (ct : IsCompact T) (su : T ⊆ core i.R i.z \ L) (pe : 0 < η)
    (limit : |I₀| ∈ Ioo 0 τ)
    (cal : ∀ φ, Stress.meridional i.toTestFace.map (l • i.Y) φ = μ*I₀)
    {W : Set (Parameter K)} (nw : W ∈ 𝓝 (0,restrictJet K n μ j)) :
    ∃ ζ : ℝ, |ζ| = 1 ∧ Coils e l μ p q η τ I₀ ζ T L D H W := by
  have t : Tendsto (embed K n μ) (𝓝 (0,j)) (𝓝 (0,restrictJet K n μ j)) :=
    (embed K n μ).continuous.continuousAt
  obtain ⟨ζ,u,orient,N,m,ok,run⟩ := solve r hp pl b d away ev a aj nj s out cp inc ct su pe limit cal
    (show (embed K n μ) ⁻¹' (W ∩ {w | e.models l D L i.X i.Y H w}) ∈ 𝓝 (0,j) from
      t (inter_mem nw em))
  refine ⟨ζ,u,orient,N,m,ok,?_⟩
  filter_upwards [run] with ρ h
  obtain ⟨clear,pair,amps,w,⟨z,model⟩,zero,wind,allow,fields⟩ := h
  rw [g.pressure] at zero
  obtain ⟨R,agree⟩ := fields
  rw [g.a,g.b,g.c,g.e] at agree
  exact ⟨clear,pair,amps,embed K n μ w,z,model,zero,hardware wind,allow,R,agree⟩
end PeriodAudit

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
