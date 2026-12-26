/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphBaseTraces

/-! # Normalized trace selections with prescribed values at the reference surface -/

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

theorem normalized_graphs (i o : CurvedFace) (pi : ∀ a b, 0 < i.R a b)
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
    [CompactSpace ↥K] {n : ℕ} (l : ℝ) (j : Jet K n)
    (agree : ∀ y : K, jetValue j y = I y) :
    ∃ A B C D : SurfacePair → VectorModes,
      (spectralTrace (s := 18) (by norm_num)).Reference i A B 0 ∧
      (spectralTrace (s := 18) (by norm_num)).Reference o C D 0 ∧
      ∀ᶠ x in 𝓝 (0 : SurfacePair),
        i.OnGraphs o l (l • j) (synthesis 19 x.1) (synthesis 19 x.2)
          (fun q => vectorEval (s := 18) (by norm_num) q (A x))
          (fun q => vectorEval (s := 18) (by norm_num) q (B x))
          (fun q => vectorEval (s := 18) (by norm_num) q (C x))
          (fun q => vectorEval (s := 18) (by norm_num) q (D x)) := by
  classical
  obtain ⟨A,ea⟩ := reference_modes i pi (.inl fi)
  obtain ⟨B,eb⟩ := reference_modes i pi (.inr gi)
  obtain ⟨C,ec⟩ := reference_modes o po (.inl go)
  obtain ⟨D,ed⟩ := reference_modes o po (.inr ho)
  let value := fun y : VectorModes => fun q => vectorEval (s := 18) (by norm_num) q y
  have one : value A = i.X ∘ i.toTestFace.map := funext fun q => (ea q).trans (fi q)
  have two : value B = i.Y ∘ i.toTestFace.map := funext fun q => (eb q).trans (gi q)
  have three : value C = o.X ∘ o.toTestFace.map := funext fun q => (ec q).trans (go q)
  have four : value D = o.Y ∘ o.toTestFace.map := funext fun q => (ed q).trans (ho q)
  have ref := base_graphs i o dom oi oo nest inside cf cg a ma base vf vg fi gi go ho j agree
  rw [← one,← two,← three,← four] at ref
  let ok := fun (x : SurfacePair) (u v w y : VectorModes) =>
    i.OnGraphs o 1 j (synthesis 19 x.1) (synthesis 19 x.2) (value u) (value v) (value w) (value y)
  have ev : ∀ᶠ x in 𝓝 (0 : SurfacePair), ∃ u v w y, ok x u v w y :=
    spectral_incident_graphs i o pi po dom oi oo nest inside cf cg ch ci' vi a ma base
      vf vg vh fi gi go ho zero_lt_one j agree
  have sel (x : SurfacePair) : ∃ u v w y, (x = 0 → u = A ∧ v = B ∧ w = C ∧ y = D) ∧
      ((∃ r s t z, ok x r s t z) → ok x u v w y) := by
    by_cases hx : x = 0
    · subst x
      exact ⟨A,B,C,D,fun _ => ⟨rfl,rfl,rfl,rfl⟩,fun _ => ref⟩
    by_cases e : ∃ r s t z, ok x r s t z
    · obtain ⟨r,s,t,z,h⟩ := e
      exact ⟨r,s,t,z,fun h => (hx h).elim,fun _ => h⟩
    exact ⟨A,B,C,D,fun _ => ⟨rfl,rfl,rfl,rfl⟩,fun h => (e h).elim⟩
  choose u v w y h using sel
  obtain ⟨hu,hv,hw,hy⟩ := (h 0).1 rfl
  refine ⟨u,v,w,y,?_,?_,?_⟩
  · intro q
    rw [hu,hv]
    exact ⟨congrFun one q,congrFun two q⟩
  · intro q
    rw [hw,hy]
    exact ⟨congrFun three q,congrFun four q⟩
  filter_upwards [ev] with x hx
  exact scale_graphs ((h x).2 hx) l

end Persist.GraphMetric
end PlasmaLean.Circular.Construction.Flow
