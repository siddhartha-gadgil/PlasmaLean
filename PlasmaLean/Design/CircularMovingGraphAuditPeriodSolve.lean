/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphAuditPeriodAlign

/-! # The same thick coils achieve the pressure, period, frame and decay conditions -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
open PolynomialField Vacuum Design.RationalStellarator Real Rotation
open Set Metric Harmonic Axis Fields CoilControl PhaseData SmoothBoundary
open Filter Topology MeasureTheory
open scoped RealInnerProductSpace Topology

open PlasmaLean.Circular.Construction.Flow.Persist
open Stress Fields.QSRank SmoothBoundary Forms Control Newtonian
open InnerProductSpace Module Frequency CurvedFace
open scoped ContDiff Convolution
namespace PeriodAudit
open CoilControl.Newton TraceAudit ShapeAudit ShapeDerivative TraceProduct
variable {i o : CurvedFace} {K : Set Space} [CompactSpace ↥K] {n : ℕ} {μ : ℝ}
    {l p q : ℝ} {j : loopSpan K n μ}

open AmbientShift
variable {U V L T Z : Set Space} {F G H Y : Space → Space}
    {D : SurfacePair →ₗ[ℝ] (Space → Space)} {η I τ : ℝ}

def Solves (v : Values i o j) (l p q η τ I ζ : ℝ) (T L : Set Space)
    (D : SurfacePair →ₗ[ℝ] (Space → Space)) (W : Set (Knobs K n μ)) : Prop :=
  Aligned i o ζ ∧ ∃ (N : ℕ) (m : Fin N → Mount), (∀ i, LoopOK K (m i).line) ∧
    ∀ᶠ ρ : ℝ in 𝓝[>] 0, (∀ i, (m i).Clear K ρ) ∧
      Pairwise (fun a b => Disjoint ((m a).tube ρ) ((m b).tube ρ)) ∧
      ∃ (amps : Fin N → ℝ) (w : Knobs K n μ), w ∈ W ∧
        v.physical l p q w = 0 ∧ Tubes m ρ amps w.2 ∧
        |(1+w.1.2)*I| ∈ Ioo 0 τ ∧
        ∃ R : Realization i o l μ p q η I 1 ζ L T (⋃ h, (m h).tube ρ)ᶜ D
          i.X (volumeField μ (totalCurrent m ρ amps)) w.1.1 w.1.2,
          R.Matches K i.Y (v.A (outward i l w)) (v.B (outward i l w))
            (v.C (outward i l w)) (v.D (outward i l w))

-- At depth three, instance search for ContDiffAt on this product hits the heartbeat limit.
-- Use Lean’s default depth just for the definition.
set_option maxSynthPendingDepth 1 in
def Linearized (v : Values i o j) (l p q : ℝ) : Prop :=
  let F := v.physical l p q
  ContDiffAt ℝ 1 F (0, j) ∧ F (0, j) = 0 ∧
    Shape i o (shapePart F j) ∧ Detected i o 1 F j

theorem solve (r : ReferenceStack i o l μ p q U V Z) (hp : 0 < μ) (pl : 0 < l)
    (b : Base i o U V K i.X i.Y H) (d : Deformation i o K L D)
    (away : circle 0 ∉ L) {v : Values i o j}
    (ev : ∀ᶠ w in 𝓝 (0, j), Realized v l D L i.X i.Y H w) (a : Linearized v l p q)
    (aj : InSpan j) (nj : j.val ≠ 0)
    (s : CurvedFace) (out : s.Outward (core s.R s.z))
    (cp : IsCompact (closure (core s.R s.z))) (inc : K ⊆ core s.R s.z)
    (ct : IsCompact T) (su : T ⊆ core i.R i.z \ L) (pe : 0 < η)
    (limit : |I| ∈ Ioo 0 τ)
    (cal : ∀ φ, Stress.meridional i.toTestFace.map (l • i.Y) φ = μ * I)
    {W : Set (Knobs K n μ)} (nw : W ∈ 𝓝 (0, j)) :
    ∃ ζ : ℝ, |ζ| = 1 ∧ Solves v l p q η τ I ζ T L D W := by
  obtain ⟨ζ,pos,orient,cal₂⟩ := oriented_align r cal
  have cal₁ (φ) : 1 * Stress.meridional i.toTestFace.map (l • i.Y) φ = μ*I := by rw [one_mul,cal]
  have prep := pending b d ev ct su pl pe
  have t : Tendsto (fun w : Knobs K n μ => w.1.2) (𝓝 (0,j)) (𝓝 (0:ℝ)) := continuousAt_fst.snd
  have at0 : Tendsto (fun w : Knobs K n μ => -w.1.1) (𝓝 (0,j)) (𝓝 (0 : SurfacePair)) := by
    simpa only [Prod.fst_zero, neg_zero] using
      (show Continuous (fun w : Knobs K n μ => -w.1.1) by fun_prop).continuousAt
        (x := (0,j)) |>.tendsto
  have nu : ∀ᶠ w : Knobs K n μ in 𝓝 (0,j), PlasmaAt i o D i.X i.Y l (-w.1.1) :=
    at0.eventually (d.plasma r)
  obtain ⟨N,m,ok,go⟩ := fixed_circles a.2.2.1 a.2.2.2 a.1 a.2.1 aj nj
    (inter_mem (inter_mem nw nu) (inter_mem prep (t.eventually (allow limit))))
  refine ⟨ζ,pos,orient,N,m,ok,?_⟩
  filter_upwards [go] with ρ h
  obtain ⟨clear,dis,amps,w,⟨⟨e,cell⟩,pnd,tiny⟩,zero,valid⟩ := h
  have ⟨_,_,_,_,_,sub,_,vac,eq⟩ := valid
  exact ⟨clear,dis,amps,w,e,zero,valid,tiny,
    finish b hp pl away su r.po r.thin s out cp inc (zero_inner r) cal₁ cal₂
      cell pnd zero vac sub eq⟩
end PeriodAudit

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
