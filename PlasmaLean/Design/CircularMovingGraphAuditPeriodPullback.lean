/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphAuditPeriodJet
public import PlasmaLean.Design.CircularMovingGraphAuditPeriodMove

/-! # Pulling all four one-sided field traces back to the reference labels -/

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
variable {i o : CurvedFace} {l η : ℝ}

def four (i o : CurvedFace) (l η : ℝ) : Set TraceTuple := {z |
  C1 η (l • evaluated z.2.1) ((l • i.X) ∘ i.toTestFace.map) ∧
  C1 η (l • evaluated z.2.2.1) ((l • i.Y) ∘ i.toTestFace.map) ∧
  C1 η (l • evaluated z.2.2.2.1) ((l • o.X) ∘ o.toTestFace.map) ∧
  C1 η (l • evaluated z.2.2.2.2) ((l • o.Y) ∘ o.toTestFace.map)}

theorem near_four (p : 0 < η) : NearTraces i o (four i o l η) := by
  intro A B C D a b c d
  let y : TraceTuple := (0,A,B,C,D)
  have ta : Tendsto (fun z : TraceTuple => z.2.1) (𝓝 y) (𝓝 A) := continuousAt_snd.fst
  have tb : Tendsto (fun z : TraceTuple => z.2.2.1) (𝓝 y) (𝓝 B) := continuousAt_snd.snd.fst
  have tc : Tendsto (fun z : TraceTuple => z.2.2.2.1) (𝓝 y) (𝓝 C) := continuousAt_snd.snd.snd.fst
  have td : Tendsto (fun z : TraceTuple => z.2.2.2.2) (𝓝 y) (𝓝 D) := continuousAt_snd.snd.snd.snd
  have ea : (l • i.X) ∘ i.toTestFace.map = fun q => l • evaluated A q :=
    funext fun q => congrArg (l • ·) (a q).symm
  have eb : (l • i.Y) ∘ i.toTestFace.map = fun q => l • evaluated B q :=
    funext fun q => congrArg (l • ·) (b q).symm
  have ec : (l • o.X) ∘ o.toTestFace.map = fun q => l • evaluated C q :=
    funext fun q => congrArg (l • ·) (c q).symm
  have ed : (l • o.Y) ∘ o.toTestFace.map = fun q => l • evaluated D q :=
    funext fun q => congrArg (l • ·) (d q).symm
  unfold four
  rw [ea,eb,ec,ed]
  exact (ta.eventually (near_one l p A)).and ((tb.eventually (near_one l p B)).and
    ((tc.eventually (near_one l p C)).and (td.eventually (near_one l p D))))

structure Pull (i o : CurvedFace) (l η : ℝ) (Ψ : Space ≃ₜ Space) (F G H : Space → Space) : Prop where
  inner : C1 η (F ∘ Ψ ∘ i.toTestFace.map) ((l • i.X) ∘ i.toTestFace.map)
  first : C1 η (G ∘ Ψ ∘ i.toTestFace.map) ((l • i.Y) ∘ i.toTestFace.map)
  last : C1 η (G ∘ Ψ ∘ o.toTestFace.map) ((l • o.X) ∘ o.toTestFace.map)
  outer : C1 η (H ∘ Ψ ∘ o.toTestFace.map) ((l • o.Y) ∘ o.toTestFace.map)

theorem pull_four {A B C D : VectorModes} {x y : ScalarModes}
    (h : ((x,y),A,B,C,D) ∈ four i o l η) {K Ω : Set Space} {n : ℕ} {j : Jet K n}
    (v : TraceVacuum l j (evaluated A) (evaluated B) (evaluated C) (evaluated D))
    {Ψ : Space ≃ₜ Space} (a : ∀ z, Ψ (i.toTestFace.map z) = torusMap v.R v.z z)
    (b : ∀ z, Ψ (o.toTestFace.map z) = torusMap v.S v.w z)
    {H : Space → Space} (vac : VacuumField Ω H) (sub : K ⊆ Ω) (ej : j = jet K n H) :
    Pull i o l η Ψ v.F v.G (H + v.correction.Y) := by
  have f : v.F ∘ Ψ ∘ i.toTestFace.map = l • evaluated A := funext fun z =>
    (congrArg v.F (a z)).trans (v.trace₁ z)
  have g : v.G ∘ Ψ ∘ i.toTestFace.map = l • evaluated B := funext fun z =>
    (congrArg v.G (a z)).trans (v.trace₂ z)
  have g' : v.G ∘ Ψ ∘ o.toTestFace.map = l • evaluated C := funext fun z =>
    (congrArg v.G (b z)).trans (v.trace₃ z)
  have e : (H + v.correction.Y) ∘ Ψ ∘ o.toTestFace.map = l • evaluated D := by
    ext1 z
    refine (congrArg (H + v.correction.Y) (b z)).trans ?_
    have t := v.trace₄ z
    have ev (p : ↥K) : jetValue j p = H p := by rw [ej,jetValue_vacuum vac sub]
    rw [ev] at t
    exact t
  constructor
  · rw [f]; exact h.1
  · rw [g]; exact h.2.1
  · rw [g']; exact h.2.2.1
  · rw [e]; exact h.2.2.2
end PeriodAudit

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
