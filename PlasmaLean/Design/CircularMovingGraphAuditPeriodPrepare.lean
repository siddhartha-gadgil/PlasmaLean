/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphAuditPeriodRealize
public import PlasmaLean.Design.CircularMovingGraphAuditPeriodPullback
public import PlasmaLean.Design.CircularMovingGraphCoreAccuracy

/-! # Quantitative geometric and field control for a common winding realization -/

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
variable {i o : CurvedFace} {l μ p q η : ℝ} {U V D V₀ S : Set Space}

def Prepared (i o : CurvedFace) (l : ℝ) (V₀ S : Set Space) (η : ℝ)
    (x : SurfacePair) {K : Set Space} {n : ℕ} {j : Jet K n}
    {A B C D : Plane → Space} (v : TraceVacuum l j A B C D) (H : Space → Space) : Prop :=
  (∃ Ψ : Space ≃ₜ Space, Moves i o V₀ S η x Ψ ∧
    Ψ '' core i.R i.z = core v.R v.z ∧ Ψ '' core o.R o.z = core v.S v.w ∧
    Pull i o l η Ψ v.F v.G (H + v.correction.Y)) ∧
  S ⊆ core v.R v.z ∧ VacuumField (core v.R v.z) v.F ∧
  InteriorAccuracy (l • i.X) v.F S 1 η ∧
  FluxFrame (torusMap v.R v.z) (v.F ∘ torusMap v.R v.z) (v.G ∘ torusMap v.R v.z) ∧
  FluxFrame (torusMap v.S v.w) (v.G ∘ torusMap v.S v.w)
    ((H + v.correction.Y) ∘ torusMap v.S v.w)

theorem prepare (r : ReferenceStack i o l μ p q U V D) (pl : 0 < l)
    (op : IsOpen V₀) (ai : range i.toTestFace.map ⊆ V₀) (ao : range o.toTestFace.map ⊆ V₀)
    (cp : IsCompact S) (su : S ⊆ core i.R i.z) (pe : 0 < η) :
    ∃ E : Set TraceTuple, NearTraces i o E ∧
      ∀ x ∈ E, ∀ {K Ω : Set Space} {n : ℕ} {j : Jet K n}
        (v : TraceVacuum l j (evaluated x.2.1) (evaluated x.2.2.1)
          (evaluated x.2.2.2.1) (evaluated x.2.2.2.2)),
        torusMap v.R v.z = i.chart (synthesis 19 x.1.1) →
        torusMap v.S v.w = o.chart (synthesis 19 x.1.2) →
        ∀ {H : Space → Space}, VacuumField Ω H → K ⊆ Ω → j = jet K n H →
        Prepared i o l V₀ S η x.1 v H := by
  obtain ⟨T,L,ct,st,openL,acc⟩ := r.prepare_core cp su 1 pe
  have ti : Disjoint (S ∪ T) (range i.toTestFace.map) :=
    disjoint_left.mpr fun _ h => pathComponentIn_subset (union_subset su st h)
  have to' : Disjoint (S ∪ T) (range o.toTestFace.map) :=
    disjoint_left.mpr fun _ h => pathComponentIn_subset (r.nest (subset_closure (union_subset su st h)))
  have m := motions r op ai ao (cp.union ct).isClosed ti to' pe
  obtain ⟨c,pc,near⟩ := near_trace_gap i o
  let gaps : Set TraceTuple :=
    {z | TraceGap (evaluated z.2.1) (evaluated z.2.2.1) c ∧
         TraceGap (evaluated z.2.2.2.1) (evaluated z.2.2.2.2) c}
  let G : Set TraceTuple := {z | ∃ Ψ, Moves i o V₀ (S ∪ T) η z.1 Ψ}
  refine ⟨G ∩ (gaps ∩ (four i o l η ∩ L)),?_,?_⟩
  · intro A B C D a b e f
    exact inter_mem ((show ContinuousAt (@Prod.fst SurfacePair _) ((0,A,B,C,D) : TraceTuple) from continuousAt_fst) m)
      (inter_mem (near A B C D a b e f)
        (inter_mem (near_four pe A B C D a b e f) (openL A B C D a b e f)))
  rintro x ⟨⟨Ψ,mov⟩,⟨gi,go⟩,jets,small⟩ K Ω n j v inn out H vac sub eq
  have fi : ∀ z, Ψ (i.toTestFace.map z) = torusMap v.R v.z z := inn.symm ▸ mov.inner
  have fo : ∀ z, Ψ (o.toTestFace.map z) = torusMap v.S v.w z := out.symm ▸ mov.outer
  have mi := (carry_graph_core i Ψ mov.axis fi).1
  have mo := (carry_graph_core o Ψ mov.axis fo).1
  obtain ⟨sc,vf,h⟩ := acc x small v mov.regular (mov.fixes.mono subset_union_right) fi mi inn
  have u : Moves i o V₀ S η x.1 Ψ := { mov with fixes := mov.fixes.mono subset_union_left }
  exact ⟨⟨Ψ,u,mi,mo,pull_four jets v fi fo vac sub eq⟩,sc,vf,h,
    moved_frames i o r.pi r.po v inn out pl pc gi go vac sub eq⟩
end PeriodAudit

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
