/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphIncidentFamily
public import PlasmaLean.Design.CircularMovingGraphExteriorCurrent
public import PlasmaLean.Design.CircularMovingGraphExteriorNoFlux
public import PlasmaLean.Design.CircularMovingGraphExteriorRecovery

/-! # Realizing exterior fields from vacuum data on the fixed domain -/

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
theorem ShiftEnergy.realized_incident_family (h : ShiftEnergy i o 19 D L)
    (cp : IsCompact L) (c : ContDiff ℝ 15 (fun p : SurfacePair × Space => D p.1 p.2))
    (fix : ∀ t x, x ∉ L → D t x = 0)
    (oi : i.Outward (core i.R i.z)) (oo : o.Outward (core o.R o.z))
    (nest : closure (core i.R i.z) ⊆ core o.R o.z)
    (F : G → Space → Space)
    {K U V : Set Space} (dom : Stress.StackDomains i.R i.z o.R o.z U V K)
    (sub : L ⊆ interior K) (inside : closure (core o.R o.z) ⊆ interior K)
    (po : ∀ a b, 0 < o.R a b)
    (reg : ∀ w, Reference19 (core o.R o.z)ᶜ (interior K) (F w))
    (curl : ∀ w x, x ∈ (core o.R o.z)ᶜ ∩ interior K → fieldCurl (F w) x = 0)
    (obs : ∀ q, ∃ R : G →L[ℝ] Space, ∀ w, R w = F w (o.toTestFace.map q))
    (tan : ∀ w q, ∃ y, fderiv ℝ o.toTestFace.map q y = F w (o.toTestFace.map q))
    (mem : ∀ w, MemLp (F w) 2 (volume.restrict ((core o.R o.z)ᶜ ∩ L)))
    (H : G →L[ℝ] ShellL2 (core o.R o.z)ᶜ)
    (rep : ∀ w, H w = (graphLoad_mem cp (mem w)).toLp (L.indicator (F w)))
    {n : ℕ} {l : ℝ} (j : G → Jet K n) (I : G → Space → Space)
    (ci : ∀ w, ContDiffOn ℝ 2 (I w) (interior K))
    (vac : ∀ w y, y ∈ interior K → fieldCurl (I w) y = 0 ∧ fieldDiv (I w) y = 0)
    (agree : ∀ w (y : K), jetValue (j w) y = l • I w y)
    (background : ∀ w, ∃ a : HarmonicSide (core o.R o.z)ᶜ,
      MemLp a.Y 2 (volume.restrict (core o.R o.z)ᶜ) ∧
      EqOn (F w) (I w + a.Y) (core o.R o.z)ᶜ)
    (div : ∀ w y, y ∈ (core o.R o.z)ᶜ ∩ interior K → fieldDiv (F w) y = 0)
    (geom : ∀ᶠ x in 𝓝 (0 : SurfacePair), ∃ Ψ : Space ≃ₜ Space,
      (∀ y, Ψ y = y + D x y) ∧ RegularMove Ψ ∧
      Ψ '' core o.R o.z = pathComponentIn (range (movedPoint Ψ o))ᶜ (circle 0) ∧
      movedPoint Ψ o = o.chart (synthesis 19 x.2)) :
    ∃ T : SurfacePair → G →L[ℝ] VectorModes, ContDiffAt ℝ 1 T 0 ∧
      (∀ w q, vectorEval (s := 18) (by norm_num) q (T 0 w) = F w (o.toTestFace.map q)) ∧
      ∀ᶠ x in 𝓝 (0 : SurfacePair), ∀ w, ExteriorTrace l (j w) (o.chart (synthesis 19 x.2))
        (fun q => vectorEval (s := 18) (by norm_num) q (T x w)) := by
  refine h.incident_family cp c fix oi oo nest F dom sub inside po reg curl obs tan mem H rep
    j I ci vac agree background ?_
  have rl (w) : Reference19 (core o.R o.z)ᶜ L (F w) := by
    obtain ⟨Ω,op,inc,r⟩ := reg w
    exact ⟨Ω,op,fun _ m => inc ⟨m.1,sub m.2⟩,r⟩
  obtain ⟨W,_,_,_,J,v,sharp,cv,zv,sol⟩ := h.exterior_operator cp c fix oi oo nest F rl mem H rep
  have axis : circle 0 ∈ core i.R i.z := by
    obtain ⟨δ,pδ,go'⟩ := oi
    exact mem_pathComponentIn_self
      (pathComponentIn_nonempty_iff.mp ⟨_,(go' _ ⟨half_pos pδ,half_lt_self pδ⟩ 0).1⟩)
  have sep : Disjoint (range i.toTestFace.map) (range o.toTestFace.map) := by
    apply disjoint_left.mpr
    intro p hp
    have m : p ∈ closure (core i.R i.z) := by
      rw [i.closure_core_eq oi]
      exact .inr hp
    exact pathComponentIn_subset (nest m)
  have ax := nest (subset_closure axis)
  have flux := exterior_no_flux_uniform D cp sub (c.of_le (by norm_num)) fix o oo dom.co
  filter_upwards [geom,sol,flux] with x gx sx nx w
  obtain ⟨Ψ,mov,r,img,chart⟩ := gx
  have fx (y) (hy : y ∉ interior K) : Ψ y = y := by
    rw [mov,fix x y (fun m => hy (sub m)),add_zero]
  let u := J (v x w)
  have hu := (sx w u).mpr rfl
  have nf := nx Ψ mov r (F w) (reg w).regular.localRegular (div w) (tan w) u hu
  have data := (sharp (v x w)).moved_exterior_current oo ax dom.co dom.oo sep r fx
    (reg w).regular.localRegular (curl w)
  obtain ⟨S,P,_,win,inc,sk,pr,t⟩ :=
    r.recover_exterior o oo dom.oo dom.co inside fx cp sub (reg w).regular nf data
  exact ⟨Ψ,S,P,u,mov,r,win,inc,sk,img,chart,hu,pr,t⟩

end Persist.GraphMetric
end PlasmaLean.Circular.Construction.Flow
