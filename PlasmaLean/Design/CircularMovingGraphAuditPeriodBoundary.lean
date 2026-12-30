/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphAuditPeriodSmall

/-! # Physical pressure matching, frames and trace control on the normal surface pair -/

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

open AmbientShift

variable {U V L T : Set Space} {F G H : Space → Space}
    {D : SurfacePair →ₗ[ℝ] (Space → Space)} {η : ℝ}

structure Boundary (i o : CurvedFace) (l μ p q η : ℝ) (Φ : Space ≃ₜ Space)
    (P Q Y : Space → Space) : Prop where
  close : Pull i o l η Φ P Q Y
  independent : ∃ c > (0:ℝ),
    TraceGap (P ∘ movedPoint Φ i) (Q ∘ movedPoint Φ i) c ∧
    TraceGap (Q ∘ movedPoint Φ o) (Y ∘ movedPoint Φ o) c
  inner : ∀ r, p-q + (‖P (movedPoint Φ i r)‖^2-‖Q (movedPoint Φ i r)‖^2)/(2*μ) = 0
  outer : ∀ r, q + (‖Q (movedPoint Φ o r)‖^2-‖Y (movedPoint Φ o r)‖^2)/(2*μ) = 0

def Room (v : Values i o j) (l η : ℝ) (w : Knobs K n μ) : Prop :=
  ∃ k > (0:ℝ), let z := outward i l w
      TraceGap (evaluated (v.A z)) (evaluated (v.B z)) k ∧
    TraceGap (evaluated (v.C z)) (evaluated (v.D z)) k ∧ samples v l w ∈ four i o l η

theorem room (v : Values i o j) (l : ℝ) (pe : 0 < η) :
    ∀ᶠ w in 𝓝 (0,j), Room v l η w := by
  obtain ⟨k,pk,h⟩ := near_trace_gap i o
  filter_upwards [near_samples v l h,near_samples v l (near_four pe)] with w g f
  exact ⟨k,pk,g.1,g.2,f⟩

theorem boundary {v : Values i o j} {w : Knobs K n μ} (hp : 0 < μ) (pl : 0 < l)
    (e : Room v l η w) (zero : v.physical l p q w = 0)
    {Φ : Space ≃ₜ Space} {P Q Y : Space → Space}
    (a : ∀ r, P (movedPoint Φ i r) = l • evaluated (v.A (outward i l w)) r)
    (b : ∀ r, Q (movedPoint Φ i r) = l • evaluated (v.B (outward i l w)) r)
    (c : ∀ r, Q (movedPoint Φ o r) = l • evaluated (v.C (outward i l w)) r)
    (d : ∀ r, Y (movedPoint Φ o r) = l • evaluated (v.D (outward i l w)) r) :
    Boundary i o l μ p q η Φ P Q Y := by
  obtain ⟨k,pk,g,h,small⟩ := e
  have f : P ∘ Φ ∘ i.toTestFace.map = l • evaluated (v.A (outward i l w)) := funext a
  have r : Q ∘ Φ ∘ i.toTestFace.map = l • evaluated (v.B (outward i l w)) := funext b
  have u : Q ∘ Φ ∘ o.toTestFace.map = l • evaluated (v.C (outward i l w)) := funext c
  have y : Y ∘ Φ ∘ o.toTestFace.map = l • evaluated (v.D (outward i l w)) := funext d
  have val (z) := v.physical_eq hp pl p q w z
  have triv : synthesis 18 0 = 0 := map_zero (values (s := 18) (by norm_num))
  refine ⟨⟨?_,?_,?_,?_⟩,⟨l*k,mul_pos pl pk,g.scale pl a b,h.scale pl c d⟩,?_,?_⟩
  · rw [f]; exact small.1
  · rw [r]; exact small.2.1
  · rw [u]; exact small.2.2.1
  · rw [y]; exact small.2.2.2
  · intro z
    rw [a,b]
    exact (val z).1.symm.trans (by rw [zero,Prod.fst_zero,triv]; rfl)
  · intro z
    rw [c,d]
    exact (val z).2.symm.trans (by rw [zero,Prod.snd_zero,triv]; rfl)
end PeriodAudit

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
