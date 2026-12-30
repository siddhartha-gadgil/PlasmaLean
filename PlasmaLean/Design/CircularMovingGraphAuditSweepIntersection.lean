/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphAuditSweepPotential

/-! # Intersection for degree-one graphs in a prescribed annulus -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow
open PolynomialField Vacuum Design.RationalStellarator Real Rotation
open Set Metric Harmonic Axis Fields CoilControl PhaseData SmoothBoundary
open Filter Topology MeasureTheory
open scoped RealInnerProductSpace Classical Topology Interval
open Control Forms Contract CircleEquation
open PlasmaLean.Circular.CoilControl.Newton
open PhaseData Stress Persist
namespace Persist
open GraphMetric

namespace InteriorSeed
open BandAction
variable {p : Poly} (s : InteriorSeed p)

/-- The field is vacuum throughout the tube. It need not admit angular
coordinates away from the protected collar. -/
structure Around (B : Space → Space) (a : ℝ) : Prop where
  window : Window B a
  include_band : s.collar ⊆ {x | infDist x mirrorAxis < a}

theorem Around.runs {s : InteriorSeed p} {B : Space → Space} {a : ℝ}
    (h : s.Around B a) {q : Plane} (t : Travels s.region B (2*π) q) :
    Runs B a q := by
  obtain ⟨X,c,e,l⟩ := t
  exact ⟨X,c,e,fun r m => ⟨(l r m).1,h.include_band
    (thickening_subset_cthickening _ _ (l r m).2.1),(l r m).2.2⟩⟩

variable {B : Space → Space}

theorem swept_intersection {a r : ℝ} (ann : s.Around B a)
    (dyn : s.Dynamics B) (le : r ≤ s.r) (maps : MapsTo s.d.chart.C (band s.f r) (ball 0 a))
    {Y : ℝ → Plane} (cy : ContDiff ℝ 2 Y)
    (dy : ∀ t, Y (t+2*π) = Y t + ((2*π,0):Plane))
    (my : ∀ t, Y t ∈ band s.f r)
    (py : ∀ t, 0 < deriv (fun u => (Y u).1) t) :
    let T := lifted s.d (back B (2*π))
    (∀ t, T (Y t) ∈ band s.f r) →
    (∀ t, 0 < deriv (fun u => (T (Y u)).1) t) →
    ∃ t u, T (Y t) = Y u := by
  intro T mz pz
  obtain ⟨_,_,dt,tw,ar⟩ := dyn
  have sub : band s.f r ⊆ band s.f s.r := fun _ m => lt_of_lt_of_le m le
  have cz : ContDiff ℝ 2 (T ∘ Y) := contDiff_iff_contDiffAt.mpr fun t =>
    (tw _ (sub (my t))).2.2.2.1.contDiffAt.comp t cy.contDiffAt
  have dz (t) : (T ∘ Y) (t+2*π) = (T ∘ Y) t + ((2*π,0):Plane) := by
    rw [Function.comp_apply,dy]
    exact dt _
  have reg := ar.2.2.2.2.1
  have an : AnalyticOnNhd ℝ (area s.d B) (band s.f r) :=
    fun q m => (reg _ (Or.inl (sub m))).1
  apply meet_of_action s.af s.pf an (fun _ m => (reg _ (Or.inl (sub m))).2) ar.1
    (cy.of_le (by norm_num)) (cz.of_le (by norm_num)) dy dz my mz py pz
  have pc : Function.Periodic s.d.chart.C ((2*π,0) : Plane) := fun x => (chart_periodic s.d x).1
  have pa : Function.Periodic (primitive (area s.d B) s.f) ((2*π,0):Plane) := by
    intro q
    have e (y : ℝ) : area s.d B (q.1+2*π,y) = area s.d B (q.1,y) := by simpa using ar.1 (q.1,y)
    simp [primitive,s.pf q.1,e]
  obtain ⟨A,ca,act⟩ := ann.window.potential (orient s.d)
  have run (q) (m : q ∈ band s.f r) := ann.runs (tw q (sub m)).1
  obtain ⟨_,_,_,_,chart⟩ := signed_chart s.d
  have cc (q) (m : q ∈ band s.f r) : ContDiffAt ℝ 2 s.d.chart.C q :=
    (chart q (s.ins (sub m))).1.contDiffAt
  apply chart_action_transfer (B := A) s.af.contDiff s.pf pa pc
    (fun q m => (primitive_regular s.af an m).1)
    (fun q m => (ca _ (maps m) (run q m)).1) cc _ cy cz dy dz my mz
  · have eq : s.d.chart.C ∘ (T ∘ Y) = back B (2*π) ∘ (s.d.chart.C ∘ Y) :=
      funext fun t => (tw _ (sub (my t))).2.2.1.2.1
    rw [eq]
    exact (act _ (contDiff_iff_contDiffAt.mpr fun t => (cc _ (my t)).comp t cy.contDiffAt)
      (fun t => by rw [Function.comp_apply,dy]; exact pc _) (fun t => maps (my t))
      (fun t => run _ (my t))).symm
  · intro q m
    rw [(primitive_regular s.af an m).2,(ca _ (maps m) (run q m)).2,area,mul_assoc]

end InteriorSeed

end Persist
end PlasmaLean.Circular.Construction.Flow
