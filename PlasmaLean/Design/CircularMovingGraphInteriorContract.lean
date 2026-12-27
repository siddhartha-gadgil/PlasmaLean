/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphInteriorNested
public import PlasmaLean.Design.CircularMovingGraphInteriorCurrent

/-! # Embedded current-free transform for two nested realized tori -/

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

/-- The analytic field tori enclose strictly nested cores inside the open
plasma region. The two measuring angles are independently arbitrary. -/
def ContractPair (o : InteriorSeed p) (B : Space → Space) (U : Set Space) : Prop :=
  ∃ R z S w, s.RealizedTorus B R z ∧ o.RealizedTorus B S w ∧
    Disjoint (range (torusMap R z)) (range (torusMap S w)) ∧
    range (torusMap R z) ⊆ U ∧ range (torusMap S w) ⊆ U ∧
    closure (core R z) ⊆ core S w ∧ range (torusMap R z) ⊆ core S w ∧
    core R z ⊂ core S w ∧ closure (core S w) ⊆ U ∧
    ∀ μ φ ψ : ℝ, 0 < μ →
      EmbeddedCurrentFreeTransform μ B {⟨R,z,s.ι,φ⟩,⟨S,w,o.ι,ψ⟩} 0 (1/3)

/-- Transfer the suspended return graphs to the actual piecewise field,
and use convex meridional neighborhoods to certify zero current. -/
theorem contract_pair (o : InteriorSeed p) (pl : 0 < l)
    (si : s.collar ⊆ core v.R v.z) (so : o.collar ⊆ core v.R v.z)
    {e₀ e₁ e₂ : ℝ} (pe₀ : 0 < e₀) (lt₁ : e₀ < e₁) (lt₂ : e₁ < e₂) (unit : e₂ < 1)
    (ci : s.collar ⊆ {x | infDist x mirrorAxis ∈ Ioo e₀ e₁})
    (co : o.collar ⊆ {x | infDist x mirrorAxis ∈ Ioo e₁ e₂})
    (di : s.Dynamics (l⁻¹ • v.F)) (doo : o.Dynamics (l⁻¹ • v.F))
    {Y Z : ℝ → Plane} {H₁ I₁ H₂ I₂ : ℝ → ℝ} {η₁ η₂ : ℝ}
    (yi : LiftCurve (s.lift (l⁻¹ • v.F)) H₁ I₁ s.d.Ω η₁ Y)
    (mi : ∀ t, Y t ∈ band s.f s.r)
    (zo : LiftCurve (o.lift (l⁻¹ • v.F)) H₂ I₂ o.d.Ω η₂ Z)
    (mo : ∀ t, Z t ∈ band o.f o.r)
    (vac : VacuumField (core v.R v.z) v.F)
    (tube : {x | infDist x mirrorAxis ≤ e₂} ⊆ core v.R v.z)
    (ang1 : ∃ Θ, PoloidalAngle (sweepR (l⁻¹ • v.F) (s.d.chart.C ∘ Y) s.d.Ω s.d.k)
      (sweepZ (l⁻¹ • v.F) (s.d.chart.C ∘ Y) s.d.Ω s.d.k) (fun _ => 1) (fun _ => 0) Θ)
    (ang2 : ∃ Θ, PoloidalAngle (sweepR (l⁻¹ • v.F) (o.d.chart.C ∘ Z) o.d.Ω o.d.k)
      (sweepZ (l⁻¹ • v.F) (o.d.chart.C ∘ Z) o.d.Ω o.d.k) (fun _ => 1) (fun _ => 0) Θ) :
    s.ContractPair o (v.field H) (core v.R v.z) := by
  obtain ⟨i,j,dis,ins,out,nest,inner,proper,cl⟩ :=
    s.realized_nested_pair v H o pl si so pe₀ lt₁ lt₂ unit ci co di doo yi mi zo mo
  have pe := (pe₀.trans lt₁).trans lt₂
  have sub : cthickening e₂ mirrorAxis ⊆ core v.R v.z := by
    intro x hx
    have le := ENNReal.toReal_mono ENNReal.ofReal_ne_top (mem_cthickening_iff.mp hx)
    rw [ENNReal.toReal_ofReal pe.le] at le
    exact tube le
  have near {x : Space} (h : infDist x mirrorAxis < e₂) : x ∈ cthickening e₂ mirrorAxis :=
    thickening_subset_cthickening _ _ ((mem_thickening_iff_infDist_lt mirrorAxis_nonempty).mpr h)
  obtain ⟨Θ,a₁⟩ := ang1
  obtain ⟨Φ,a₂⟩ := ang2
  refine ⟨_,_,_,_,i,j,dis,ins,out,nest,inner,proper,cl.trans tube,?_⟩
  exact current_pair i j (v.vacuum_field_core H vac) pe sub
    (fun _ hx => near ((ci (i.inside hx)).2.trans lt₂))
    (fun _ hx => near (co (j.inside hx)).2)
    ⟨i.field,_,_,Θ,a₁⟩ ⟨j.field,_,_,Φ,a₂⟩

end Persist.InteriorSeed
end PlasmaLean.Circular.Construction.Flow
