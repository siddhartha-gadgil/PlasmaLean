/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphAuditPolarSign
public import PlasmaLean.Design.CircularMovingGraphAuditIncidentSpan
public import PlasmaLean.Design.CircularMovingGraphAuditPeriodRoom

/-! # Coils and signed meridians for the reference of the fixed-wall theorem -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
open Set Filter Topology Fields MeasureTheory Real
open scoped Interval
open PolynomialField Vacuum Design.RationalStellarator Real Rotation
open Harmonic Axis Control Forms Contract CircleEquation
open PlasmaLean.Circular.CoilControl.Newton

open PhaseData Frequency CoilControl CoilControl.SmoothBoundary
open CurvedFace
open scoped RealInnerProductSpace
open AmbientShift
open scoped ContDiff

open Metric

namespace TraceAudit
open Stress Fields.CylAlgebra TraceProduct ShapeAudit CircleAudit
open scoped Classical

open ReferenceAudit

variable {i o : CurvedFace} {l μ p q τ I₀ κ η₀ : ℝ} {P : Poly} {R z : ℝ → ℝ → ℝ}
    {Ω V O N K : Set Space} {I : Space → Space} {a : HarmonicSide (core o.R o.z)ᶜ}

/-- Given the compact regions of the approximation argument, use the
same incident field and normal extension for the trace maps, linearization
and coil correction. Both corrected poloidal periods use positive labels. -/
def Correction (i o : CurvedFace) (l μ p q τ I₀ : ℝ)
    (I : Space → Space) (a : HarmonicSide (core o.R o.z)ᶜ) (K : Set Space)
    [CompactSpace ↥K] : Prop :=
  InX K μ (l • I) ∧ (∀ y ∉ K, ∀ d, InX K μ (CircleAudit.moment y d)) ∧
  ∀ V₀ : Set Space, IsOpen V₀ →
    range i.toTestFace.map ⊆ V₀ → range o.toTestFace.map ⊆ V₀ →
    ∃ (D : SurfacePair →ₗ[ℝ] (Space → Space)) (L : Set Space)
      (h : X K) (v : Data i o h),
      L ⊆ V₀ ∧ circle 0 ∉ L ∧ Deformation i o K L D ∧
      (∃ C > (0:ℝ), ∀ k ≤ 15, ∀ x y, ‖iteratedFDeriv ℝ k (D x) y‖ ≤ C * ‖x‖) ∧
      (∀ y : K, h.val y = l • I y) ∧ v.Result l μ p q ∧
      (∀ᶠ w in 𝓝 (0,h), v.models l D L i.X i.Y (I + a.Y) w) ∧
      ∀ T : Set Space, IsCompact T → T ⊆ core i.R i.z \ V₀ →
        ∀ η > (0:ℝ),
        (∀ᶠ w in 𝓝 (0,h), (ContDiffAt ℝ 1 (l • v.A) w ∧ ContDiffAt ℝ 1 (l • v.B) w ∧
            ContDiffAt ℝ 1 (l • v.C) w ∧ ContDiffAt ℝ 1 (l • v.E) w ∧
            ContDiffAt ℝ 1 (v.pressure l μ p q) w) ∧
          ∃ Φ P Q, v.Solution D l w Φ P Q ∧ T ⊆ Φ '' core i.R i.z ∧
            ∀ y ∈ T, ‖P y - (l • i.X) y‖ < η ∧
              ‖fderiv ℝ P y - fderiv ℝ (l • i.X) y‖ < η) ∧
        ∀ W ∈ 𝓝 (0,h),
        PeriodAudit.Coils v l μ p q η τ I₀ 1 T L D (I + a.Y) W

theorem correction [CompactSpace ↥K] (base : Basis P R z κ η₀)
    (fi : Inner P R z κ l μ p q τ I₀ i Ω)
    (fo : Outer l μ p q τ I₀ i o Ω V O) (hp : 0 < μ)
    (e : IncidentAudit.Germ o O N I a) (inside : closure (core o.R o.z) ⊆ interior K)
    (s : CurvedFace) (out : s.Outward (core s.R s.z))
    (cp : IsCompact (closure (core s.R s.z))) (radius : ∀ a u, 0 < s.R a u)
    (thin : ∀ x ∈ closure (core s.R s.z), Metric.infDist x mirrorAxis < 1)
    (sc : closure (core s.R s.z) ⊆ core o.R o.z ∪ N) (inc : K ⊆ core s.R s.z) :
    Correction i o l μ p q τ I₀ I a K := by
  have axis : mirrorAxis ⊆ core i.R i.z := by
    rw [fi.region]
    obtain ⟨r,h,u⟩ := base.tube
    exact fun _ v => u ((infDist_zero_of_mem v).trans_lt h)
  obtain ⟨span,dipoles⟩ := CircleAudit.intrinsic s out cp radius thin sc (e.vac.smul l) inc hp
  refine ⟨span,dipoles,?_⟩
  intro V₀ op ai ao
  obtain ⟨D,L,h,v,sub,away,lift,bound,val,res,model,good⟩ :=
    traces_and_coils fo.stack hp fi.positive fi.bound fi.period e inside
      s out cp radius thin sc inc op ai ao
  refine ⟨D,L,h,v,sub,away,lift,bound,val,res,model,?_⟩
  intro T ct st η pη
  obtain ⟨reg,run⟩ := good T ct st η pη
  refine ⟨reg,?_⟩
  intro W w
  obtain ⟨_,_,co⟩ := run W w
  exact co.positive fo.stack axis fi.outside.labels fo.outside.labels

/-- The reference theorem supplies all data, including the auxiliary
compact solid and the exterior Neumann solution. Here the shell hypothesis
is used only to choose the nested auxiliary regions. -/
theorem reference_coils (base : Basis P R z κ η₀)
    (fi : Inner P R z κ l μ p q τ I₀ i Ω)
    (fo : Outer l μ p q τ I₀ i o Ω V O) (hp : 0 < μ)
    {σ : ℝ} (budget : CoerciveShells i p q μ l o O σ) :
    ∃ (N : Set Space) (I : Space → Space) (a : HarmonicSide (core o.R o.z)ᶜ),
      IncidentAudit.Germ o O N I a ∧ IncidentAudit.WeakNeumann o I a.Y ∧
      ∃ A c : ℝ → ℝ → ℝ, EmbeddedTorus A c ∧ AnalyticOnNhd ℝ (torusMap A c) univ ∧
        let K := closure (core A c)
        ∃ cp : IsCompact K, closure (core o.R o.z) ⊆ interior K ∧
          (∀ x ∈ K, infDist x mirrorAxis < 1) ∧
          letI : CompactSpace ↥K := isCompact_iff_compactSpace.mp cp
          Correction i o l μ p q τ I₀ I a K := by
  have r := fo.stack
  obtain ⟨N,I,a,e,g⟩ := IncidentAudit.incident o r.oo r.dom.co r.po r.thin
    (r.unscaled_vac fi.positive) fo.collar.2 (r.unscaled_period fi.positive)
  obtain ⟨A,c,emb,an,cp,inc,thin,_,⟨s,out,cs,ps,ts,sc,sub⟩,_⟩ :=
    PeriodAudit.auxiliary r.oo r.thin e budget
  refine ⟨N,I,a,e,g,A,c,emb,an,cp,inc,thin,?_⟩
  let _ : CompactSpace ↥(closure (core A c)) := isCompact_iff_compactSpace.mp cp
  exact correction base fi fo hp e inc s out cs ps ts sc sub

end TraceAudit

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
