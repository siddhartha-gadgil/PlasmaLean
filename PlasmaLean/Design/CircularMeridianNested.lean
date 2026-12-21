/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMeridianFilaments
public import PlasmaLean.Design.CircularNestedExit

/-! # A common external circulation control for the two fixed vacuum tori -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow
open PolynomialField Vacuum Design.RationalStellarator Real Rotation
open Set Harmonic Axis Filter MeasureTheory Control
open PhaseData Contract Forms Fields Liouville

open CoilControl

/-- The auxiliary filament is tested on the original surfaces. No assertion of
invariance of the surfaces under addition of its field is made. -/
theorem linked_construction (ε : ℝ) (he : 0 < ε) (small : ε < 1) :
    ∃ (p : Poly) (a b ι κ : ℝ) (U v V u : ℝ → ℝ → ℝ),
      IsHarmonic p ∧ Seed.Fits p ∧ 0 < a ∧
      IrrationalTorus p U v ι ∧ IrrationalTorus p V u κ ∧
      NoRescaling p U v ∧ NoRescaling p V u ∧
      IsLeast (range (torusRadius U v)) a ∧ IsLeast (range (torusRadius V u)) b ∧
      (∀ x, torusRadius U v x < b/2) ∧ (∀ x, torusRadius V u x < ε) ∧
      Disjoint (range (torusMap U v)) (range (torusMap V u)) ∧
      (∀ L : ℝ, 0 < L → NestedCores (L • target p) U v V u a b ε) ∧
      ThermalExit (target p) (core U v) ∧ ThermalExit (target p) (shell U v V u) ∧
      LoopOK (closure (core V u)) link ∧
      ∀ μ d : ℝ, 0 < μ → ∃ I, ∀ θ φ : ℝ,
        poloidalPeriod (linkField μ I) U v φ = 0 ∧
        toroidalPeriod (linkField μ I) U v θ = d ∧
        poloidalPeriod (linkField μ I) V u φ = 0 ∧
        toroidalPeriod (linkField μ I) V u θ = d := by
  obtain ⟨p,θ,a,b,ι,κ,U,v,V,u,hh,hp,ap,i,o,ni,no,am,bm,lo,hi,disj,n,pair⟩ :=
    confined_construction ε he small
  have h : NestedCores (target p) U v V u a b ε := by simpa using n 1 one_pos
  obtain ⟨c,s⟩ := nested_exit h i o
  have cl : closure (core V u) ⊆ {x | Metric.infDist x mirrorAxis ≤ ε} :=
    closure_minimal (fun _ hx => (show Metric.infDist _ mirrorAxis < ε from h.outer.outer hx).le)
      (isClosed_le (Metric.continuous_infDist_pt _) continuous_const)
  refine ⟨p,a,b,ι,κ,U,v,V,u,hh,hp,ap,i,o,ni,no,am,bm,lo,hi,disj,n,c,s,
    link_ok (fun x hx => lt_of_le_of_lt (cl hx) small), ?_⟩
  intro μ d pos
  have be := (bm.2 (mem_range_self (0:ℝ × ℝ))).trans_lt (hi 0)
  have ti := thin_of_radius (i.2.1 1 one_pos).R_pos (fun x => (lo x).trans (by linarith))
  have to' := thin_of_radius (o.2.1 1 one_pos).R_pos (fun x => (hi x).trans small)
  refine ⟨d / axisPeriod (linkField μ 1), fun θ φ => ?_⟩
  have a₁ := link_periods i.2.2.2.2.1.toPeriodicC2Torus ti μ
    (d / axisPeriod (linkField μ 1)) θ φ
  have a₂ := link_periods o.2.2.2.2.1.toPeriodicC2Torus to' μ
    (d / axisPeriod (linkField μ 1)) θ φ
  rw [link_scaled pos d] at a₁ a₂
  exact ⟨a₁.1,a₁.2,a₂⟩

end PlasmaLean.Circular.Construction.Flow
