/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphAuditPeriodPrepare
public import PlasmaLean.Design.CircularMovingGraphAuditIncidentSpan

/-! # Simultaneous period, support, frame and accuracy conclusions for one set of coils -/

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

open PeriodAudit

theorem ReferenceStack.precise {i o : CurvedFace} {l μ p q : ℝ} {U V D : Set Space}
    (r : ReferenceStack i o l μ p q U V D) (hp : 0 < μ) (pl : 0 < l)
    {K : Set Space} [CompactSpace ↥K] {n : ℕ}
    (inside : closure (core o.R o.z) ⊆ interior K)
    {H I : Space → Space}
    (ch : Reference19 (core o.R o.z)ᶜ (interior K) H)
    (a : HarmonicSide (core o.R o.z)ᶜ)
    (ma : MemLp a.Y 2 (volume.restrict (core o.R o.z)ᶜ))
    (base : EqOn H (I + a.Y) (core o.R o.z)ᶜ)
    (vh : ∀ x ∈ (core o.R o.z)ᶜ ∩ interior K, fieldCurl H x = 0 ∧ fieldDiv H x = 0)
    (ho : ∀ q, H (o.toTestFace.map q) = o.Y (o.toTestFace.map q))
    (s : CurvedFace) (out : s.Outward (core s.R s.z))
    (cp : IsCompact (closure (core s.R s.z))) {O : Set Space}
    (radius : ∀ a u, 0 < s.R a u)
    (thin : ∀ x ∈ closure (core s.R s.z), Metric.infDist x mirrorAxis < 1)
    (sc : closure (core s.R s.z) ⊆ O) (vac : VacuumField O I)
    (inc : K ⊆ core s.R s.z)
    {S V₀ : Set Space} (op : IsOpen V₀)
    (ai : range i.toTestFace.map ⊆ V₀) (ao : range o.toTestFace.map ⊆ V₀)
    (cs : IsCompact S) (su : S ⊆ core i.R i.z) {η τ I₀ σ ζ : ℝ}
    (pe : 0 < η) (limit : |I₀| ∈ Ioo 0 τ)
    (z : Stress.ZeroPeriod i.toTestFace.map (l • i.X))
    (cal₁ : ∀ φ, σ * Stress.meridional i.toTestFace.map (l • i.Y) φ = μ*I₀)
    (cal₂ : ∀ φ, ζ * Stress.meridional o.toTestFace.map (l • i.Y) φ = μ*I₀)
    {W : Set ((SurfacePair × ℝ) × Jet K n)} (nw : W ∈ 𝓝 (0,l • jet K n I))
    {E : Set TraceTuple} (near : NearTraces i o E) :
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
            Stress.Equilibrium Cᶜ μ (v.pressure p q) (v.field (volumeField μ J)) ∧
            Ratios i o i.X i.Y (volumeField μ J) s v ∧ |s| < η ∧ |(1+s)*I₀| ∈ Ioo 0 τ ∧
            Prepared i o l V₀ S η (x₁,x₂) v (volumeField μ J) ∧
            Stress.ZeroPeriod (torusMap v.R v.z) v.F ∧
            (∀ φ, σ * Stress.meridional (torusMap v.R v.z) v.G φ = (1+s)*μ*I₀) ∧
            (∀ φ, ζ * Stress.meridional (torusMap v.S v.w) v.G φ = (1+s)*μ*I₀) ∧
            Stress.ZeroPeriod (torusMap v.S v.w) (volumeField μ J + v.correction.Y) := by
  obtain ⟨L,openL,prep⟩ := prepare r pl op ai ao cs su pe
  have both : NearTraces i o (E ∩ L) :=
    fun _ _ _ _ a b c d => inter_mem (near _ _ _ _ a b c d) (openL _ _ _ _ a b c d)
  have t : Tendsto (fun w : (SurfacePair × ℝ) × Jet K n => w.1.2)
      (𝓝 (0,l • jet K n I)) (𝓝 (0:ℝ)) := continuousAt_fst.snd
  have small : ∀ᶠ s in 𝓝 (0:ℝ), |s| < η := continuousAt_id.abs.eventually
    (gt_mem_nhds (by simpa using pe))
  have win : W ∩ {w | |w.1.2| < η ∧ |(1+w.1.2)*I₀| ∈ Ioo 0 τ} ∈ 𝓝 (0,l • jet K n I) :=
    inter_mem nw (t.eventually (small.and (allow limit)))
  obtain ⟨N,m,ok,go⟩ := r.exact hp pl inside ch a ma base vh ho s out cp radius thin sc vac inc win both
  refine ⟨N,m,ok,?_⟩
  filter_upwards [go] with ρ h
  obtain ⟨clear,dis,b,x,y,u,j,⟨w,sm,al⟩,dens,nz,pv,bnd,cp',away,supp,vac',eq,A,B,C,F,⟨e,ne⟩,
    ji,jo,v,inn,outer,bal,per⟩ := h
  exact ⟨clear,dis,b,x,y,u,j,w,dens,nz,pv,bnd,cp',away,supp,vac',eq,A,B,C,F,e,ji,jo,v,inn,outer,bal,
    per,sm,al,prep _ ne v inn outer vac' away eq,per.calibrated z cal₁ cal₂⟩

end Persist.GraphMetric
end PlasmaLean.Circular.Construction.Flow
