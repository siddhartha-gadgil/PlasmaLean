/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphIncidentRealization

/-! # Localized energy bounds from pointwise observations -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow
open Set Filter Topology Fields MeasureTheory Real
open scoped Interval
open PolynomialField Vacuum Design.RationalStellarator Real Rotation
open Harmonic Axis Control Forms Contract CircleEquation
open PlasmaLean.Circular.CoilControl.Newton

namespace Persist.GraphMetric

open PhaseData Frequency CoilControl CoilControl.SmoothBoundary
open CurvedFace
open scoped RealInnerProductSpace

open Fields.QSRank AmbientShift
open scoped ShapeCoefficient ContDiff

variable {D : SurfacePair →ₗ[ℝ] (Space → Space)} {i o : CurvedFace}
    {L : Set Space}


variable {G : Type} [NormedAddCommGroup G] [NormedSpace ℝ G] [CompleteSpace G]

/-- Pointwise linear measurements on the active region suffice for a bounded
operator into the localized energy space, by the closed graph theorem. -/
theorem incident_local_operator {U : Set Space} (mu : MeasurableSet U)
    (cp : IsCompact L) (F : G → Space → Space)
    (mem : ∀ w, MemLp (F w) 2 (volume.restrict (U ∩ L)))
    (point : ∀ x ∈ U ∩ L, ∃ R : G →L[ℝ] Space, ∀ w, R w = F w x) :
    ∃ H : G →L[ℝ] ShellL2 U,
      ∀ w, H w = (graphLoad_mem cp (mem w)).toLp (L.indicator (F w)) := by
  let f (w : G) := (graphLoad_mem cp (mem w)).toLp (L.indicator (F w))
  have a (w : G) : f w =ᵐ[volume.restrict U] L.indicator (F w) :=
    (graphLoad_mem cp (mem w)).coeFn_toLp
  have e (x : Space) (hx : x ∈ U) :
      ∃ R : G →L[ℝ] Space, ∀ w, L.indicator (F w) x = R w := by
    by_cases h : x ∈ L
    · obtain ⟨R,p⟩ := point x ⟨hx,h⟩
      exact ⟨R,fun w => by rw [indicator_of_mem h,p]⟩
    exact ⟨0,fun w => by rw [indicator_of_notMem h]; rfl⟩
  let T : G →ₗ[ℝ] ShellL2 U := {
    toFun := f
    map_add' := fun w z => by
      apply Lp.ext
      filter_upwards [ae_restrict_mem mu,a (w+z),a w,a z,Lp.coeFn_add (f w) (f z)]
        with x hx hwz hw hz he
      obtain ⟨R,p⟩ := e x hx
      rw [he,Pi.add_apply,hwz,hw,hz,p,p,p,map_add]
    map_smul' := fun r w => by
      change f (r • w) = r • f w
      apply Lp.ext
      filter_upwards [ae_restrict_mem mu,a (r • w),a w,Lp.coeFn_smul r (f w)]
        with x hx hr hw he
      obtain ⟨R,p⟩ := e x hx
      rw [he,Pi.smul_apply,hr,hw,p,p,map_smul] }
  have c : Continuous T := by
    apply T.continuous_of_seq_closed_graph
    intro v w y hv hy
    obtain ⟨m,hm,am⟩ := (tendstoInMeasure_of_tendsto_Lp hy).exists_seq_tendsto_ae
    apply Lp.ext
    filter_upwards [ae_restrict_mem mu,am,a w,ae_all_iff.mpr (fun n => a (v n))]
      with x hx ax hw he
    obtain ⟨R,p⟩ := e x hx
    change y x = f w x
    rw [hw,p]
    exact tendsto_nhds_unique ax (((R.continuous.tendsto _).comp
      (hv.comp hm.tendsto_atTop)).congr' (.of_forall fun j =>
        ((he (m j)).trans (p _)).symm))
  exact ⟨⟨T,c⟩,fun _ => rfl⟩

/-- Reference regularity supplies local integrability. Only pointwise bounded
observations of the field need to be supplied by the incident family. -/
theorem incident_bounds {K : Set Space} (cp : IsCompact L) (sub : L ⊆ interior K)
    (oo : o.Outward (core o.R o.z)) (inside : closure (core o.R o.z) ⊆ interior K)
    (F : G → Space → Space)
    (reg : ∀ w, Reference19 (core o.R o.z)ᶜ (interior K) (F w))
    (point : ∀ x ∈ (core o.R o.z)ᶜ ∩ interior K,
      ∃ R : G →L[ℝ] Space, ∀ w, R w = F w x) :
    (∀ q, ∃ R : G →L[ℝ] Space, ∀ w, R w = F w (o.toTestFace.map q)) ∧
    ∃ (mem : ∀ w, MemLp (F w) 2 (volume.restrict ((core o.R o.z)ᶜ ∩ L)))
      (H : G →L[ℝ] ShellL2 (core o.R o.z)ᶜ),
      ∀ w, H w = (graphLoad_mem cp (mem w)).toLp (L.indicator (F w)) := by
  have op : IsOpen (core o.R o.z) :=
    o.emb.periodicTorus.isCompact_range_torusMap.isClosed.isOpen_compl.pathComponentIn _
  have mem (w) := (reference_support (reg w)
    (closure_minimal Subset.rfl op.isClosed_compl) sub cp).2
  refine ⟨?_,mem,incident_local_operator op.measurableSet.compl cp F mem
    (fun x hx => point x ⟨hx.1,sub hx.2⟩)⟩
  intro q
  apply point
  refine ⟨fun hx => pathComponentIn_subset hx (mem_range_self q),inside ?_⟩
  rw [o.closure_core_eq oo]
  exact .inr (mem_range_self q)

end Persist.GraphMetric
end PlasmaLean.Circular.Construction.Flow
