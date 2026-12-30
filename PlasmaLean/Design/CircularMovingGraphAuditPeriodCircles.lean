/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphAuditPeriodEliminate

/-! # Fixed circles followed by common radius and exact pressure correction -/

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

abbrev Knobs (K : Set Space) [CompactSpace ↥K] (n : ℕ) (μ : ℝ) :=
  (Pair × ℝ) × loopSpan K n μ

def Tubes {N : ℕ} (m : Fin N → Mount) (ρ : ℝ) (amps : Fin N → ℝ) (z : loopSpan K n μ) : Prop :=
  (∀ i, (∫ p in Metric.closedBall (0 : DiskPoint) ρ, (m i).density ρ (amps i) p) = amps i) ∧
  (0 < N ∧ amps ≠ 0 ∧ totalCurrent m ρ amps ≠ 0) ∧
  (0 < volume (Function.support (totalCurrent m ρ amps))) ∧
  BoundedWinding μ (totalCurrent m ρ amps) ∧
  let C := ⋃ i, (m i).tube ρ
  let J := totalCurrent m ρ amps
  IsCompact C ∧ K ⊆ Cᶜ ∧ (∀ x ∉ C, J x = 0) ∧ VacuumField Cᶜ (volumeField μ J) ∧
  (z : Jet K n) = jet K n (volumeField μ J)

def InSpan (j : loopSpan K n μ) : Prop :=
  j ∈ closure (Submodule.span ℝ (incident (circles (K:=K) (n:=n) (μ:=μ) le_rfl)) : Set (loopSpan K n μ))

theorem fixed_circles {F : Knobs K n μ → Pair}
    (a : Shape i o (shapePart F j)) (b : Detected i o 1 F j)
    (c : ContDiffAt ℝ 1 F (0,j)) (z : F (0,j) = 0)
    (aj : InSpan j) (nj : j.val ≠ 0)
    {E : Set (Knobs K n μ)} (ne : E ∈ 𝓝 (0,j)) :
    ∃ (N : ℕ) (m : Fin N → Mount), (∀ i, LoopOK K (m i).line) ∧
      ∀ᶠ ρ : ℝ in 𝓝[>] 0, (∀ i, (m i).Clear K ρ) ∧
        Pairwise (fun i k => Disjoint ((m i).tube ρ) ((m k).tube ρ)) ∧
        ∃ (amps : Fin N → ℝ) (w : Knobs K n μ), w ∈ E ∧ F w = 0 ∧ Tubes m ρ amps w.2 := by
  have nz : ∀ᶠ w : Knobs K n μ in 𝓝 (0,j), w.2.val ≠ 0 :=
    (show ContinuousAt (fun w : Knobs K n μ => w.2.val) (0,j) from
      (continuous_subtypeVal.comp continuous_snd).continuousAt).eventually (eventually_ne_nhds nj)
  have cl : IsClosed (loopSpan K n μ : Set (Jet K n)) := isClosed_closure
  let : CompleteSpace (loopSpan K n μ) := cl.completeSpace_coe
  have sol := finite_solution c z (blocks _ _ c) (augment_fredholm a.fredholm _)
    (eliminate a b) aj (inter_mem ne nz)
  obtain ⟨N,m,ok,evt⟩ := bundle_solution le_rfl cl sol
  refine ⟨N,m,ok,?_⟩
  filter_upwards [evt] with ρ h
  obtain ⟨clear,sep,amps,x,y,⟨e,h₀⟩,zero,eq⟩ := h
  have eq' := (eq.trans (winding_jets clear μ amps n).symm).trans (total_jet m clear μ amps n)
  have n' : jet K n (volumeField μ (totalCurrent m ρ amps)) ≠ 0 := eq' ▸ h₀
  obtain ⟨cp,off,supp,vac,_⟩ := finite_vacuum (μ:=μ) ok clear amps
  exact ⟨clear,sep,amps,(x,y),e,zero,
    fun i => (m i).winding_cut (amps i) (clear i).1 (clear i).2.1,
    winding_nonzero n',winding_positive_volume n',bounded_winding m clear μ amps,
    cp,off,supp,vac,eq'⟩
end PeriodAudit

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
