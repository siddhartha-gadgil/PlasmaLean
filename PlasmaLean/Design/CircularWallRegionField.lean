/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularWallLocalNoThrough
public import PlasmaLean.Design.CircularWallVacuumFlux
public import PlasmaLean.Design.CircularWallPlasmaFlux

/-! # Localization of the equilibrium tangency laws -/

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

open PhaseData Stress

def RegionField (D : Set Space) (Y : Space → Space) :=
  IsCompact (closure D) ∧ NoThrough D (closure D) Y ∧
  ∃ U : Set Space, VacuumField U Y ∧ closure D ⊆ U

theorem CurvedStack.region_fields {R z S w : ℝ → ℝ → ℝ} {V : Set Space}
    {F G : Space → Space} {L μ P Q H x b : ℝ}
    (s : CurvedStack R z S w V (L • F) G L μ P Q H x b)
    (innerFrame : WallFrame (torusMap R z) (F ∘ torusMap R z) (G ∘ torusMap R z)) :
    RegionField (core R z) (L • F) ∧
    RegionField (core S w \ core R z) (L • G) := by
  obtain ⟨δ,W,_,d,vf,vg,_,_,_,_,outerFrame,_⟩ := s
  have tang {A c : ℝ → ℝ → ℝ} {X : Space → Space} {U : Plane → Plane}
      (e : ∀ q, fderiv ℝ (torusMap A c) q (U q) = (X ∘ torusMap A c) q) :
      TangentTrace A c (L • X) := fun q => ⟨L • U q,by rw [map_smul,e]; rfl⟩
  obtain ⟨_,_,_,_,f,g,_⟩ := innerFrame
  obtain ⟨_,_,_,_,h,_⟩ := outerFrame
  have sub : closure (core S w \ core R z) ⊆ closure (core S w) \ core R z :=
    closure_minimal (fun _ e => ⟨subset_closure e.1,e.2⟩) (isClosed_closure.sdiff d.oi)
  have cp := d.co.of_isClosed_subset isClosed_closure (sub.trans sdiff_subset)
  refine ⟨⟨d.ci,local_noThrough d.ci d.oi.measurableSet ?_,domain,vf,d.first⟩,
    cp,local_noThrough cp (d.oo.measurableSet.diff d.oi.measurableSet) ?_,V,vg,sub.trans d.middle⟩
  · exact fun ψ c _ => core_noThrough d vf (tang f) ψ (fun _ _ => c.contDiffAt)
  · exact fun ψ c _ => shell_noThrough d vg (tang g) (tang h) ψ (fun _ _ => c.contDiffAt)

end Persist

end PlasmaLean.Circular.Construction.Flow
