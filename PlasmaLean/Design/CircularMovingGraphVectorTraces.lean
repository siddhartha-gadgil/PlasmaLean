/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphCartesian
public import PlasmaLean.Design.CircularMovingGraphIncident
public import PlasmaLean.Design.CircularMovingOrbitTraceStack

/-! # Spectral vector traces on the prescribed pair of graphs -/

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

theorem spectral_incident_graphs (i o : CurvedFace) (pi : ∀ a b, 0 < i.R a b)
    (po : ∀ a b, 0 < o.R a b) {K U V : Set Space}
    (dom : Stress.StackDomains i.R i.z o.R o.z U V K)
    (oi : i.Outward (core i.R i.z)) (oo : o.Outward (core o.R o.z))
    (nest : closure (core i.R i.z) ⊆ core o.R o.z)
    (inside : closure (core o.R o.z) ⊆ interior K)
    {F G H : Space → Space}
    (cf : Reference19 (closure (core i.R i.z)) (interior K) F)
    (cg : Reference19 (closure (core o.R o.z) \ core i.R i.z) (interior K) G)
    (ch : Reference19 (core o.R o.z)ᶜ (interior K) H)
    {I : Space → Space} (ci' : ContDiffOn ℝ 2 I (interior K))
    (vi : ∀ x ∈ interior K, fieldCurl I x = 0 ∧ fieldDiv I x = 0)
    (a : HarmonicSide (core o.R o.z)ᶜ)
    (ma : MemLp a.Y 2 (volume.restrict (core o.R o.z)ᶜ))
    (base : EqOn H (I + a.Y) (core o.R o.z)ᶜ)
    (vf : ∀ x ∈ core i.R i.z ∩ interior K, fieldCurl F x = 0 ∧ fieldDiv F x = 0)
    (vg : ∀ x ∈ (core o.R o.z \ core i.R i.z) ∩ interior K, fieldCurl G x = 0 ∧ fieldDiv G x = 0)
    (vh : ∀ x ∈ (core o.R o.z)ᶜ ∩ interior K, fieldCurl H x = 0 ∧ fieldDiv H x = 0)
    (fi : ∀ q, F (i.toTestFace.map q) = i.X (i.toTestFace.map q))
    (gi : ∀ q, G (i.toTestFace.map q) = i.Y (i.toTestFace.map q))
    (go : ∀ q, G (o.toTestFace.map q) = o.X (o.toTestFace.map q))
    (ho : ∀ q, H (o.toTestFace.map q) = o.Y (o.toTestFace.map q))
    [CompactSpace ↥K] {n : ℕ} {l : ℝ} (pl : 0 < l) (j : Jet K n)
    (agree : ∀ y : K, jetValue j y = I y) :
    ∀ᶠ x : SurfacePair in 𝓝 0, ∃ a b d e : Frequency.VectorModes,
      i.OnGraphs o l j (synthesis 19 x.1) (synthesis 19 x.2)
        (fun q => (spectralTrace (s := 18) (by norm_num)).field q a)
        (fun q => (spectralTrace (s := 18) (by norm_num)).field q b)
        (fun q => (spectralTrace (s := 18) (by norm_num)).field q d)
        (fun q => (spectralTrace (s := 18) (by norm_num)).field q e) := by
  have fst : Tendsto Prod.fst (𝓝 (0 : SurfacePair)) (𝓝 (0 : ScalarModes)) :=
    continuous_fst.continuousAt
  have snd : Tendsto Prod.snd (𝓝 (0 : SurfacePair)) (𝓝 (0 : ScalarModes)) :=
    continuous_snd.continuousAt
  filter_upwards [sharp_incident_graphs i o pi po dom oi oo nest inside cf cg ch ci' vi
    a ma base vf vg vh fi gi go ho pl j agree,
    fst.eventually (cartesian_side i pi (.inl fi) pl),
    fst.eventually (cartesian_side i pi (.inr gi) pl),
    snd.eventually (cartesian_side o po (.inl go) pl),
    snd.eventually (cartesian_side o po (.inr ho) pl)] with x hx u v w y
  obtain ⟨Ψ,P,Q,R,_,mi,mo,h₁,h₂,h₃,h₄,tr,ei,eo⟩ := hx
  obtain ⟨A,ea⟩ := u Ψ P mi h₁ _ ei tr.tangent₁
  obtain ⟨B,eb⟩ := v Ψ Q mi h₂ _ ei tr.tangent₂
  obtain ⟨C,ec⟩ := w Ψ Q mo h₃ _ eo tr.tangent₃
  obtain ⟨D,ed⟩ := y Ψ R mo h₄ _ eo tr.tangent₄
  refine ⟨A,B,C,D,?_⟩
  rw [ea,eb,ec,ed]
  exact ⟨tr,ei,eo⟩

end Persist.GraphMetric
end PlasmaLean.Circular.Construction.Flow
