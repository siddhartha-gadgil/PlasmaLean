/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularWallBulkData

/-! # Directional and toroidal pairings for a moving face -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow
open Set Filter Topology Fields MeasureTheory Real
open scoped Interval
open PolynomialField Vacuum Design.RationalStellarator Real Rotation
open Harmonic Axis Control Forms Contract CircleEquation
open PlasmaLean.Circular.CoilControl.Newton

namespace Persist
open Metric

def Transfer (ρ : Plane → ℂ) (K X : Map3) (h : ℝ) (q : CollarData) :=
  ∀ U, (∀ z, fderiv ℝ K z (U z) = X z) →
    ∀ G : ℝ → Plane → ℂ, AnalyticOnNhd ℝ (Function.uncurry G) univ →
    (∀ r, FacePeriodic (G r)) → faceMean (ρ * faceDir U (G 0)) = q.test h G

theorem Transfer.flux {ρ : Plane → ℂ} {K X : Map3} {C E F h : ℝ} {q : CollarData}
    (tr : Transfer ρ K X h q) (ctrl : q.control h (C*E) (C*F))
    (pc : 0 < C) (pe : 0 ≤ E) (pf : 0 ≤ F) (ph : 0 < h) :
    DensityFlux ρ K X (32*C) E F h := by
  intro U du G ag per
  rw [tr U du G ag per]
  apply (q.bound (G := G) ph.le (by positivity) (by positivity) ctrl ag.contDiff).trans
  exact le_of_eq (by ring)

def ClockFace.Pairings (f : ClockFace) (ρ : Plane → ℂ) (C E F h : ℝ) :=
  let K := f.toTestFace.map
  Continuous ρ ∧
    (∃ (s : ℝ) (p : CollarData), 0 < s ∧ p.control s (C*E) (C*0) ∧
      Transfer ρ K (f.X ∘ K) s p) ∧
    ∃ q : CollarData, q.control h (C*E) (C*F) ∧ Transfer ρ K (f.Y ∘ K) h q ∧
      faceMean (f.weighted ρ) = q.y.apply h (fun _ _ => 1)

theorem ClockFace.pairings {f : ClockFace} {ρ : Plane → ℂ} {C E F h : ℝ}
    (p : f.Pairings ρ C E F h) (pc : 0 < C) (pe : 0 ≤ E) (pf : 0 ≤ F) (ph : 0 < h) :
    f.Density ρ (32*C) E F h := by
  obtain ⟨c,⟨s,p,ps,cp,tp⟩,q,cq,tq,eq⟩ := p
  refine ⟨c,Or.inr ⟨s,ps,tp.flux cp pc pe le_rfl ps⟩,tq.flux cq pc pe pf ph,?_⟩
  rw [eq]
  apply (q.y.mean ph.le (by positivity) (by positivity) cq.2.2.1).trans
  linarith [show 0 ≤ C*(h*E+F) by positivity]

end Persist

end PlasmaLean.Circular.Construction.Flow
