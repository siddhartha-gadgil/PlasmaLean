/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphAxisAuditPair

/-! # Suspended tori between disjoint radial bands -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow
open Set Filter Topology Fields MeasureTheory Real
open scoped Interval
open PolynomialField Vacuum Design.RationalStellarator Real Rotation
open Harmonic Axis Control Forms Contract CircleEquation
open PlasmaLean.Circular.CoilControl.Newton

open PhaseData Stress Metric Persist

namespace Persist.GraphMetric.AxisAudit

open CoilControl SmoothBoundary
open scoped Classical

variable {P : Poly} {s o : InteriorSeed P}
    {V : Set Space} {B : Space → Space} {l : ℝ}

private theorem suspend (pl : 0 < l) (di : s.Dynamics (l⁻¹ • B))
    (off : ∀ x ∈ s.collar, 0 < infDist x mirrorAxis) (pc : s.PhysicalCurve (l⁻¹ • B)) :
    ∃ R z, s.RealizedTorus B R z ∧ Winds (sectionPoint R z 0) ∧
      ∃ Θ, PoloidalAngle R z (fun _ => 1) (fun _ => 0) Θ := by
  obtain ⟨_,_,_,_,curve,ins,angle⟩ := pc
  obtain ⟨ir,field,_,_,emb,an,inside⟩ := s.suspend_curve di curve ins
  have tor := field l pl
  rw [smul_inv_smul₀ pl.ne',← s.d.label] at tor
  have inc := inside.trans (show s.region ⊆ s.collar from thickening_subset_cthickening _ _)
  exact ⟨_,_,⟨s.d.label.symm ▸ ir,tor,emb,an,inc⟩,s.sweep_winds di off curve ins,angle⟩

/-- The proof applies to a vacuum field on any open set containing the protected
closed tube. No continuation into the other pressure regions is needed. -/
theorem radial (pl : 0 < l) (vac : VacuumField V B)
    {e₀ e₁ e₂ : ℝ} (p₀ : 0 < e₀) (lt₁ : e₀ < e₁) (lt₂ : e₁ < e₂) (unit : e₂ < 1)
    (tube : {x | infDist x mirrorAxis ≤ e₂} ⊆ V)
    (ci : s.collar ⊆ {x | infDist x mirrorAxis ∈ Ioo e₀ e₁})
    (co : o.collar ⊆ {x | infDist x mirrorAxis ∈ Ioo e₁ e₂})
    (di : s.Dynamics (l⁻¹ • B)) (do' : o.Dynamics (l⁻¹ • B))
    (hi : s.PhysicalCurve (l⁻¹ • B)) (ho : o.PhysicalCurve (l⁻¹ • B)) :
    Pair s o B V := by
  have p₁ := p₀.trans lt₁
  have p₂ := p₁.trans lt₂
  have pi (x) (hx : x ∈ s.collar) := p₀.trans (ci hx).1
  have po (x) (hx : x ∈ o.collar) := p₁.trans (co hx).1
  obtain ⟨R,z,i,wi,Θ,ai⟩ := suspend pl di pi hi
  obtain ⟨S,w,j,wo,Φ,ao⟩ := suspend pl do' po ho
  have one := closed_core_inner (ε := e₀) i.field (fun q => (ci (i.inside (mem_range_self q))).1)
  have two := closed_core_inner (ε := e₁) j.field (fun q => (co (j.inside (mem_range_self q))).1)
  have axis : mirrorAxis ⊆ core R z := fun _ h => one (by simpa [infDist_zero_of_mem h] using p₀.le)
  have inside : range (torusMap R z) ⊆ core S w :=
    fun _ h => two (ci (i.inside h)).2.le
  have cl := wound_closure i.field wi (fun q => pi _ (i.inside (mem_range_self q))) p₁
    (lt₂.trans unit) (fun q => (ci (i.inside (mem_range_self q))).2)
  have big := wound_closure j.field wo (fun q => po _ (j.inside (mem_range_self q))) p₂ unit
    (fun q => (co (j.inside (mem_range_self q))).2)
  have incl : core R z ⊆ core S w := subset_closure.trans (cl.trans two)
  have sub : cthickening e₂ mirrorAxis ⊆ V := by
    intro x hx
    have le := ENNReal.toReal_mono ENNReal.ofReal_ne_top (mem_cthickening_iff.mp hx)
    rw [ENNReal.toReal_ofReal p₂.le] at le
    exact tube le
  have near {x : Space} (h : infDist x mirrorAxis < e₂) : x ∈ cthickening e₂ mirrorAxis :=
    thickening_subset_cthickening _ _ ((mem_thickening_iff_infDist_lt mirrorAxis_nonempty).mpr h)
  have a : range (torusMap R z) ⊆ cthickening e₂ mirrorAxis :=
    fun _ hx => near ((ci (i.inside hx)).2.trans lt₂)
  have b : range (torusMap S w) ⊆ cthickening e₂ mirrorAxis :=
    fun _ hx => near (co (j.inside hx)).2
  refine ⟨R,z,S,w,i,j,disjoint_left.mpr (fun _ h => pathComponentIn_subset (inside h)),
    a.trans sub,b.trans sub,cl.trans two,inside,⟨incl,?_⟩,big.trans tube,axis,axis.trans incl,
    reading s ai,reading o ao,InteriorSeed.current_pair i j vac p₂ sub a b
      ⟨i.field,_,_,Θ,ai⟩ ⟨j.field,_,_,Φ,ao⟩⟩
  intro h
  have m : torusMap R z 0 ∈ range (torusMap R z) := mem_range_self 0
  exact pathComponentIn_subset (h (inside m)) m

end Persist.GraphMetric.AxisAudit
end PlasmaLean.Circular.Construction.Flow
