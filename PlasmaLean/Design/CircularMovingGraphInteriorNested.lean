/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphInteriorNest
public import PlasmaLean.Design.CircularMovingGraphInteriorSuspend
public import PlasmaLean.Design.CircularShellClose

/-! # Strict nesting of the realized analytic interior tori -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow
open Set Filter Topology Fields MeasureTheory Real
open scoped Interval
open PolynomialField Vacuum Design.RationalStellarator Real Rotation
open Harmonic Axis Control Forms Contract CircleEquation
open PlasmaLean.Circular.CoilControl.Newton

open PhaseData Stress Metric Persist

namespace Persist.InteriorSeed

open CoilControl SmoothBoundary
open scoped Classical

variable {p : Poly} (s : InteriorSeed p)
variable {l : ℝ} {K : Set Space} {n : ℕ} {j : CoilControl.Jet K n}
  {a b d e : AnglePoint → Space} (v : TraceVacuum l j a b d e) (H : Space → Space)

/-- Undo the field normalization and replace the local vacuum representative
by the physical piecewise equilibrium field. -/
theorem realized_sweep (pl : 0 < l) (sub : s.collar ⊆ core v.R v.z)
    {Z : ℝ → Plane} (sw : SweptTorus s.region (l⁻¹ • v.F) Z s.d.Ω s.d.k) :
    s.RealizedTorus (v.field H) (sweepR (l⁻¹ • v.F) Z s.d.Ω s.d.k)
      (sweepZ (l⁻¹ • v.F) Z s.d.Ω s.d.k) := by
  obtain ⟨ir,field,_,_,emb,an,inside⟩ := sw
  have tor := field l pl
  rw [smul_inv_smul₀ pl.ne',← s.d.label] at tor
  have inc := inside.trans (show s.region ⊆ s.collar from thickening_subset_cthickening _ _)
  refine ⟨s.d.label.symm ▸ ir,{ tor with flow := ?_ },emb,an,inc⟩
  intro θ φ
  obtain ⟨c,hc⟩ := tor.flow θ φ
  refine ⟨c,?_⟩
  have mem := sub (inc (mem_range_self (θ,φ)))
  simp only [Forms.torusMap] at mem
  unfold sweepR sweepZ
  rw [TraceVacuum.field,piecewise_eq_of_mem _ _ _ mem]
  exact hc


theorem sweep_winds {B : Space → Space} (dyn : s.Dynamics B)
    (off : ∀ x ∈ s.collar, 0 < infDist x mirrorAxis)
    {Y : ℝ → Plane} {H I : ℝ → ℝ} {η : ℝ}
    (curve : LiftCurve (s.lift B) H I s.d.Ω η Y)
    (ins : ∀ t, Y t ∈ band s.f s.r) :
    Winds (sectionPoint (sweepR B (s.d.chart.C ∘ Y) s.d.Ω s.d.k)
      (sweepZ B (s.d.chart.C ∘ Y) s.d.Ω s.d.k) 0) := by
  have tr (t) : Travels s.region B (2*π) ((s.d.chart.C ∘ Y) t) :=
    (dyn.2.2.2.1 _ (ins t)).1
  have eq := swept_zero dyn.1 tr s.d.Ω s.d.k
  unfold sweepR sweepZ
  rw [section_at_zero eq]
  exact s.curve_winds dyn off curve.1.continuous curve.2.1 ins

/-- The actual swept maps, including their original angle labels, bound
strictly nested open cores. -/
theorem realized_nested_pair (o : InteriorSeed p) (pl : 0 < l)
    (si : s.collar ⊆ core v.R v.z) (so : o.collar ⊆ core v.R v.z)
    {e₀ e₁ e₂ : ℝ} (pe₀ : 0 < e₀) (lt₁ : e₀ < e₁) (lt₂ : e₁ < e₂) (unit : e₂ < 1)
    (ci : s.collar ⊆ {x | infDist x mirrorAxis ∈ Ioo e₀ e₁})
    (co : o.collar ⊆ {x | infDist x mirrorAxis ∈ Ioo e₁ e₂})
    (di : s.Dynamics (l⁻¹ • v.F)) (doo : o.Dynamics (l⁻¹ • v.F))
    {Y Z : ℝ → Plane} {H₁ I₁ H₂ I₂ : ℝ → ℝ} {η₁ η₂ : ℝ}
    (yi : LiftCurve (s.lift (l⁻¹ • v.F)) H₁ I₁ s.d.Ω η₁ Y)
    (mi : ∀ t, Y t ∈ band s.f s.r)
    (zo : LiftCurve (o.lift (l⁻¹ • v.F)) H₂ I₂ o.d.Ω η₂ Z)
    (mo : ∀ t, Z t ∈ band o.f o.r) :
    let B := l⁻¹ • v.F
    let R := sweepR B (s.d.chart.C ∘ Y) s.d.Ω s.d.k
    let z := sweepZ B (s.d.chart.C ∘ Y) s.d.Ω s.d.k
    let S := sweepR B (o.d.chart.C ∘ Z) o.d.Ω o.d.k
    let w := sweepZ B (o.d.chart.C ∘ Z) o.d.Ω o.d.k
    s.RealizedTorus (v.field H) R z ∧ o.RealizedTorus (v.field H) S w ∧
      Disjoint (range (torusMap R z)) (range (torusMap S w)) ∧
      range (torusMap R z) ⊆ core v.R v.z ∧ range (torusMap S w) ⊆ core v.R v.z ∧
      closure (core R z) ⊆ core S w ∧ range (torusMap R z) ⊆ core S w ∧
      core R z ⊂ core S w ∧ closure (core S w) ⊆ {x | infDist x mirrorAxis ≤ e₂} := by
  intro B R z S w
  have i := s.realized_sweep v H pl si (s.suspend_curve di yi mi)
  have j := o.realized_sweep v H pl so (o.suspend_curve doo zo mo)
  have p₁ := pe₀.trans lt₁
  have pi (x) (hx : x ∈ s.collar) := pe₀.trans (ci hx).1
  have po (x) (hx : x ∈ o.collar) := p₁.trans (co hx).1
  have wi := s.sweep_winds di pi yi mi
  have wo := o.sweep_winds doo po zo mo
  have inner := closed_core_inner (ε := e₁) j.field (fun q => (co (j.inside (mem_range_self q))).1)
  have inside : range (torusMap R z) ⊆ core S w :=
    fun _ h => inner (ci (i.inside h)).2.le
  have cl := wound_closure i.field wi (fun q => pi _ (i.inside (mem_range_self q))) p₁
    (lt₂.trans unit) (fun q => (ci (i.inside (mem_range_self q))).2)
  refine ⟨i,j,disjoint_left.mpr (fun _ h => pathComponentIn_subset (inside h)),
    i.inside.trans si,j.inside.trans so,cl.trans inner,inside,
    ⟨subset_closure.trans (cl.trans inner),?_⟩,
    wound_closure j.field wo (fun q => po _ (j.inside (mem_range_self q))) (p₁.trans lt₂)
      unit (fun q => (co (j.inside (mem_range_self q))).2)⟩
  intro h
  have m : torusMap R z 0 ∈ range (torusMap R z) := mem_range_self 0
  exact pathComponentIn_subset (h (inside m)) m

end Persist.InteriorSeed
end PlasmaLean.Circular.Construction.Flow
