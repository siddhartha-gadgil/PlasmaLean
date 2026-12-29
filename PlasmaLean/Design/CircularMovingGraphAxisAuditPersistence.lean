/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphAxisAuditRadial
public import PlasmaLean.Design.CircularMovingGraphCoreJets

/-! # Persistence for all nearby vacuum fields -/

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

/-- Two fixed reference bands and a *uniform value* tolerance on one compact
neighbourhood suffice. The domain of the perturbed field may vary. The
return disk and annular dynamics are conclusions of the construction inside
`interior_physical`, so no hypothesis about the return map appears here. -/
theorem persistent {P : Poly} (sm : SmallInterior P) (hh : IsHarmonic P)
    (hp : Seed.Fits P) {a l : ℝ} (pa : 0 < a) (pl : 0 < l) {U : Set Space}
    (sub : {x | infDist x mirrorAxis < a} ⊆ U) :
    ∃ (s o : InteriorSeed P) (T : Set Space) (ε : ℝ),
      IsCompact T ∧ T ⊆ U ∧ mirrorAxis ⊆ interior T ∧
      s.collar ⊆ interior T ∧ o.collar ⊆ interior T ∧ Disjoint s.collar o.collar ∧
      0 < ε ∧ ∀ {V : Set Space} {F : Space → Space}, VacuumField V F → T ⊆ V →
        (∀ x ∈ T, ‖F x - (l • target P) x‖ < ε) → Pair s o F V := by
  let b := min a (1/2)
  have pb : 0 < b := lt_min pa (by norm_num)
  let W := {x | infDist x mirrorAxis < b}
  have op : IsOpen W := isOpen_lt (continuous_infDist_pt _) continuous_const
  have su : W ⊆ U := fun x h =>
    sub (show infDist x mirrorAxis < a from (show infDist x mirrorAxis < b from h).trans_le (min_le_left _ _))
  have wd : W ⊆ domain := fun _ h =>
    tube_domain (show b < 1 from lt_of_le_of_lt (min_le_right _ _) (by norm_num))
      (le_of_lt (show infDist _ mirrorAxis < b from h))
  have base := (amplitude_vacuum hh l).mono op wd
  obtain ⟨S,s,o,_,_,δ,cs,sw,ax,si,so,dis,_,_,_,_,_,_,_,_,pd,dyn⟩ :=
    interior_physical sm hh hp pb pl (show {x | infDist x mirrorAxis < b} ⊆ W from Subset.rfl)
  obtain ⟨T,ct,tw,st,ε,pe,first⟩ := core_first base cs sw pd
  refine ⟨s,o,T,ε,ct,tw.trans su,ax.trans st,si.trans st,so.trans st,dis,pe,?_⟩
  intro V F vac incl close
  have sv := st.trans (interior_subset.trans incl)
  obtain ⟨di,do',_,_,hi,ho,_,_,_,p₀,lt₁,lt₂,unit,tube,ci,co⟩ :=
    dyn vac sv (first F (vac.mono isOpen_interior (interior_subset.trans incl)) close)
  exact radial pl vac p₀ lt₁ lt₂ unit (tube.trans sv) ci co di do' hi ho

end Persist.GraphMetric.AxisAudit
end PlasmaLean.Circular.Construction.Flow
