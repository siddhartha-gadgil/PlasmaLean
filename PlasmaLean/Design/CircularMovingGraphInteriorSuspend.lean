/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphInteriorDynamics
public import PlasmaLean.Design.CircularSweepTorus
public import PlasmaLean.Design.CircularMovingTraceBalance

/-! # Suspension and transfer to the realized field inside the plasma -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow
open Set Filter Topology Fields MeasureTheory Real
open scoped Interval
open PolynomialField Vacuum Design.RationalStellarator Real Rotation
open Harmonic Axis Control Forms Contract CircleEquation
open PlasmaLean.Circular.CoilControl.Newton

open PhaseData Stress Metric Persist

namespace Persist

open CoilControl SmoothBoundary
open scoped Classical

namespace InteriorSeed
variable {p : Poly} (s : InteriorSeed p)

/-- Suspension of an analytic conjugacy for the return map, using only the
perturbed field in the open collar. -/
theorem suspend_curve {B : Space → Space} (dyn : s.Dynamics B)
    {Y : ℝ → Plane} {H I : ℝ → ℝ} {a : ℝ}
    (curve : LiftCurve (lifted s.d (back B (2*π))) H I s.d.Ω a Y)
    (ins : ∀ t, Y t ∈ band s.f s.r) :
    SweptTorus s.region B (s.d.chart.C ∘ Y) s.d.Ω s.d.k :=
  sweep_torus s.d dyn.1 (band_open (continuousOn_univ.mp s.af.continuousOn) _)
    dyn.2.2.2.1 curve ins s.d.irr

/-- An analytic embedded field torus in the protected collar, with the
same irrational rotation number as the reference section. -/
structure RealizedTorus (B : Space → Space) (R z : ℝ → ℝ → ℝ) : Prop where
  irr : Irrational s.ι
  field : FieldTorus B R z s.ι
  emb : EmbeddedTorus R z
  analytic : AnalyticOnNhd ℝ (torusMap R z) univ
  inside : range (torusMap R z) ⊆ s.collar

variable {l : ℝ} {K : Set Space} {n : ℕ} {j : CoilControl.Jet K n}
  {a b d e : AnglePoint → Space} (v : TraceVacuum l j a b d e) (H : Space → Space)

/-- Undo the field normalization and replace the local vacuum representative
by the physical piecewise equilibrium field. -/
theorem realized_torus (pl : 0 < l) (sub : s.collar ⊆ core v.R v.z)
    {Z : ℝ → Plane} (sw : SweptTorus s.region (l⁻¹ • v.F) Z s.d.Ω s.d.k) :
    ∃ R z, s.RealizedTorus (v.field H) R z := by
  obtain ⟨ir,field,_,_,emb,an,inside⟩ := sw
  have tor := field l pl
  rw [smul_inv_smul₀ pl.ne',← s.d.label] at tor
  have inc := inside.trans (show s.region ⊆ s.collar from thickening_subset_cthickening _ _)
  refine ⟨_,_,s.d.label.symm ▸ ir,{ tor with flow := ?_ },emb,an,inc⟩
  intro θ φ
  obtain ⟨c,hc⟩ := tor.flow θ φ
  refine ⟨c,?_⟩
  have mem := sub (inc (mem_range_self (θ,φ)))
  simp only [Forms.torusMap] at mem
  rw [TraceVacuum.field,piecewise_eq_of_mem _ _ _ mem]
  exact hc

/-- Simultaneous realization on two disjoint protected collars. -/
theorem realized_pair (o : InteriorSeed p) (pl : 0 < l) (si : s.collar ⊆ core v.R v.z)
    (so : o.collar ⊆ core v.R v.z) (sep : Disjoint s.collar o.collar)
    {Y Z : ℝ → Plane} (i : SweptTorus s.region (l⁻¹ • v.F) Y s.d.Ω s.d.k)
    (u : SweptTorus o.region (l⁻¹ • v.F) Z o.d.Ω o.d.k) :
    ∃ R z S w, s.RealizedTorus (v.field H) R z ∧ o.RealizedTorus (v.field H) S w ∧
      Disjoint (range (torusMap R z)) (range (torusMap S w)) ∧
      range (torusMap R z) ⊆ core v.R v.z ∧ range (torusMap S w) ⊆ core v.R v.z := by
  obtain ⟨R,z,hr⟩ := s.realized_torus v H pl si i
  obtain ⟨S,w,hs⟩ := o.realized_torus v H pl so u
  exact ⟨R,z,S,w,hr,hs,sep.mono hr.inside hs.inside,hr.inside.trans si,hs.inside.trans so⟩

end InteriorSeed
end Persist
end PlasmaLean.Circular.Construction.Flow
