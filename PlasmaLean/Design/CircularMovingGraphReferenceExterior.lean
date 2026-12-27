/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingStackIncident
public import PlasmaLean.Design.CircularMovingOrbitStack

/-! # Exterior reference fields from the coercive wall family -/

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

open PhaseData Stress RotationSeries
open scoped Classical

open CoilControl SmoothBoundary

namespace GraphMetric

/-- Placing the active region inside a temporary sheet allows the incident field
and the exterior harmonic correction to reproduce the original wall field. -/
theorem reference_exterior (o : CurvedFace) (oo : o.Outward (core o.R o.z))
    (po : ∀ a u, 0 < o.R a u)
    (thin : ∀ y ∈ closure (core o.R o.z), infDist y mirrorAxis < 1)
    {D : Set Space} (vac : VacuumField D o.Y)
    (sub : range o.toTestFace.map ⊆ D)
    (zero : poloidalPeriod o.Y o.R o.z 0 = 0)
    {i : CurvedFace} {p q μ l σ : ℝ} (h : CoerciveShells i p q μ l o D σ) :
    ∃ (K : Set Space) (H I : Space → Space) (a : HarmonicSide (core o.R o.z)ᶜ)
      (s : CurvedFace) (O : Set Space),
      IsCompact K ∧ closure (core o.R o.z) ⊆ interior K ∧
      Reference19 (core o.R o.z)ᶜ (interior K) H ∧
      MemLp a.Y 2 (volume.restrict (core o.R o.z)ᶜ) ∧
      EqOn H (I + a.Y) (core o.R o.z)ᶜ ∧
      (∀ x ∈ (core o.R o.z)ᶜ ∩ interior K, fieldCurl H x = 0 ∧ fieldDiv H x = 0) ∧
      (∀ q, H (o.toTestFace.map q) = o.Y (o.toTestFace.map q)) ∧
      s.Outward (core s.R s.z) ∧ IsCompact (closure (core s.R s.z)) ∧
      (∀ a u, 0 < s.R a u) ∧
      (∀ y ∈ closure (core s.R s.z), infDist y mirrorAxis < 1) ∧
      closure (core s.R s.z) ⊆ O ∧ VacuumField O I ∧ K ⊆ core s.R s.z := by
  obtain ⟨S,w,β,_,_,t,emb,an,_,shell,_,s,os,rs,cs,ins,ts,A,c,e,_,cp,inc,nest,_⟩ :=
    h.layer_room oo vac.isOpen sub thin 1 one_pos
  obtain ⟨d,rd,zd,vh,split,a,ma,face,ext⟩ := o.shell_exterior (L := 1) oo po thin
    (by simpa using vac) (by simpa using zero) shell emb an (t 1 one_pos)
  let I := d.terminatingField o.Y
  let O := (range d.toTestFace.map)ᶜ
  simp only [one_smul] at vh split face ext
  have sc : closure (core s.R s.z) ⊆ core d.R d.z := by rwa [rd,zd]
  have oa : IsOpen (core A c) :=
    e.periodicTorus.isCompact_range_torusMap.isClosed.isOpen_compl.pathComponentIn _
  let K := closure (core A c)
  have inside : closure (core o.R o.z) ⊆ interior K :=
    nest.trans (interior_maximal subset_closure oa)
  have kd : K ⊆ core d.R d.z := inc.trans (subset_closure.trans sc)
  have ran : range o.toTestFace.map ⊆ closure (core o.R o.z) := by
    rw [o.closure_core_eq oo]
    exact subset_union_right
  have incl : (core o.R o.z)ᶜ ∩ interior K ⊆ D ∩ interior K := by
    intro x hx
    exact ⟨shell.shell ⟨subset_closure (ins (subset_closure (inc (interior_subset hx.2)))),hx.1⟩,hx.2⟩
  let H := (interior K).piecewise o.Y (I + a.Y)
  have local_eq : EqOn H o.Y (interior K) := fun _ h => piecewise_eq_of_mem _ _ _ h
  have reg : ContDiffOn ℝ 19 H (D ∩ interior K) :=
    ((vac.analyticOnNhd.contDiffOn vac.isOpen.uniqueDiffOn).mono inter_subset_left).congr (local_eq.mono inter_subset_right)
  refine ⟨K,H,I,a,s,O,cp,inside,⟨_,vac.isOpen.inter isOpen_interior,incl,reg⟩,
    ma.restrict _,?_,?_,fun q => local_eq (inside (ran (mem_range_self q))),os,cs,rs,ts,
    sc.trans pathComponentIn_subset,vh,inc⟩
  · intro x hx
    by_cases m : x ∈ interior K
    · rw [local_eq m,Pi.add_apply]
      by_cases cx : x ∈ closure (core o.R o.z)
      · rw [o.closure_core_eq oo] at cx
        rw [face (cx.resolve_left hx),Pi.sub_apply]
        unfold I
        abel
      · rw [ext cx,Pi.neg_apply,← sub_eq_add_neg]
        exact split (show x ∈ o.annulus d from ⟨kd (interior_subset m),cx⟩)
    exact piecewise_eq_of_notMem _ _ _ m
  · intro x hx
    have eq : H =ᶠ[𝓝 x] o.Y := Filter.mem_of_superset (isOpen_interior.mem_nhds hx.2) fun _ hy => local_eq hy
    rw [fieldCurl,fieldDiv,eq.fderiv_eq]
    exact ⟨vac.curl_eq_zero x (incl hx).1,vac.div_eq_zero x (incl hx).1⟩

end GraphMetric
end Persist
end PlasmaLean.Circular.Construction.Flow
