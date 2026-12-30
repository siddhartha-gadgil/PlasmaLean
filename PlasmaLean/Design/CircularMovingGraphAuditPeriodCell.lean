/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphAuditPeriodHomotopy

/-! # The exterior potential and flux on a moved normal surface -/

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

theorem image_cell (i : CurvedFace) (Φ : Space ≃ₜ Space) (base : Φ (circle 0) = circle 0) :
    Φ '' core i.R i.z = pathComponentIn (range (movedPoint Φ i))ᶜ (circle 0) := by
  have surf : Φ '' range i.toTestFace.map = range (movedPoint Φ i) :=
    by rw [← range_comp]; rfl
  have eq : Φ '' (range i.toTestFace.map)ᶜ = (range (movedPoint Φ i))ᶜ := by
    rw [image_compl_eq Φ.bijective,surf]
  apply Subset.antisymm
  · rintro _ ⟨y,hy,rfl⟩
    change JoinedIn (range i.toTestFace.map)ᶜ (circle 0) y at hy
    have h := hy.map Φ.continuous.continuousOn
    rw [eq,base] at h
    exact h
  · intro y hy
    refine ⟨Φ.symm y,?_,Φ.apply_symm_apply y⟩
    change JoinedIn (range (movedPoint Φ i))ᶜ (circle 0) y at hy
    have h := hy.map Φ.symm.continuous.continuousOn
    rw [← eq,image_image,Φ.symm_apply_eq.mpr base.symm] at h
    simp at h
    exact h


theorem edge_inside (o : CurvedFace) (oo : o.Outward (core o.R o.z))
    (Φ : Space ≃ₜ Space) : range (movedPoint Φ o) ⊆ closure (Φ '' core o.R o.z) := by
  rw [← Φ.image_closure,o.closure_core_eq oo]
  exact fun _ ⟨z,h⟩ => ⟨o.toTestFace.map z,.inr (mem_range_self z),h⟩

theorem extract {m E : Plane → Space} {A : Set Space}
    (eq : A = pathComponentIn (range m)ᶜ (circle 0))
    (t : ExteriorTrace l j.val m E) (s : range m ⊆ K)
    {Ω : Set Space} {Y : Space → Space} (vac : VacuumField Ω Y) (sub : K ⊆ Ω)
    (e : j.val = jet K n Y) :
    ∃ a : HarmonicSide Aᶜ, MemLp a.Y 2 (volume.restrict Aᶜ) ∧
      (∀ z, (Y + a.Y) (m z) = l • E z) ∧
        ∀ z, ∃ u, fderiv ℝ m z u = (Y + a.Y) (m z) := by
  subst A
  obtain ⟨a,ma,g,ta⟩ := t
  have actual (z : Plane) : (Y + a.Y) (m z) = l • E z := by
    have r := g z (s (mem_range_self z))
    rw [e,jetValue_vacuum vac sub] at r
    exact r
  exact ⟨a,ma,actual,fun z => by rw [actual]; exact ta z⟩

theorem exterior_period (o : CurvedFace) {Φ : Space ≃ₜ Space} (r : RegularMove Φ)
    {Y : Space → Space} {Ω : Set Space}
    (vac : VacuumField Ω Y) (s : range (movedPoint Φ o) ⊆ Ω)
    (zero : Stress.ZeroPeriod (movedPoint Φ o) Y)
    (a : HarmonicSide (Φ '' core o.R o.z)ᶜ) :
    Stress.ZeroPeriod (movedPoint Φ o) (Y + a.Y) := by
  have c : ContDiff ℝ 2 (movedPoint Φ o) := (r.smooth.of_le (by norm_num)).comp o.ak.contDiff
  refine add_exact c ?_ (vac.contDiffOn.continuousOn.mono s) zero a ?_
  · intro t
    apply congrArg Φ
    simpa [TestFace.map] using o.emb.periodicTorus.torusMap_add_θ (0,t)
  rintro _ ⟨z,rfl⟩ ⟨x,h,m⟩
  exact pathComponentIn_subset h ⟨z,(Φ.injective m).symm⟩
end PeriodAudit

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
