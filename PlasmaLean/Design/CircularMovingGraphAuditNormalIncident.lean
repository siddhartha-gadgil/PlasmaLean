/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphAuditNormalCarry
public import PlasmaLean.Design.CircularMovingGraphAuditNormalObservation

public import PlasmaLean.Design.CircularMovingGraphIncidentBounds
public import PlasmaLean.Design.CircularMovingGraphOrientation

/-! # Vary the incident field on the whole space of round filament jets -/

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
theorem normal_incident_family (i o : CurvedFace) {K U V L : Set Space}
    {D : SurfacePair →ₗ[ℝ] (Space → Space)} (lift : TraceAudit.Deformation i o K L D)
    (away : circle 0 ∉ L) (dom : Stress.StackDomains i.R i.z o.R o.z U V K)
    (oi : i.Outward (core i.R i.z)) (oo : o.Outward (core o.R o.z))
    (nest : closure (core i.R i.z) ⊆ core o.R o.z)
    (inside : closure (core o.R o.z) ⊆ interior K)
    (F : G → Space → Space)
    (reg : ∀ w, Reference19 (core o.R o.z)ᶜ (interior K) (F w))
    (curl : ∀ w x, x ∈ (core o.R o.z)ᶜ ∩ interior K → fieldCurl (F w) x = 0)
    (point : ∀ x ∈ (core o.R o.z)ᶜ ∩ interior K, ∃ R : G →L[ℝ] Space, ∀ w, R w = F w x)
    (tan : ∀ w q, ∃ y, fderiv ℝ o.toTestFace.map q y = F w (o.toTestFace.map q))
    {n : ℕ} {l : ℝ} (j : G → Jet K n) (I : G → Space → Space)
    (ci : ∀ w, ContDiffOn ℝ 2 (I w) (interior K))
    (vac : ∀ w y, y ∈ interior K → fieldCurl (I w) y = 0 ∧ fieldDiv (I w) y = 0)
    (agree : ∀ w (y : K), jetValue (j w) y = l • I w y)
    (background : ∀ w, ∃ a : HarmonicSide (core o.R o.z)ᶜ,
      MemLp a.Y 2 (volume.restrict (core o.R o.z)ᶜ) ∧
      EqOn (F w) (I w + a.Y) (core o.R o.z)ᶜ)
    (div : ∀ w y, y ∈ (core o.R o.z)ᶜ ∩ interior K → fieldDiv (F w) y = 0) :
    ∃ T : SurfacePair → G →L[ℝ] VectorModes, ContDiffAt ℝ 1 T 0 ∧
      (∀ w q, vectorEval (s := 18) (by norm_num) q (T 0 w) = F w (o.toTestFace.map q)) ∧
      ∀ᶠ x in 𝓝 (0 : SurfacePair), ∀ w, ExteriorTrace l (j w) (o.normalChart (synthesis 19 x.2))
        (fun q => vectorEval (s := 18) (by norm_num) q (T x w)) := by

  obtain ⟨obs,mem,H,rep⟩ := incident_bounds lift.compact lift.sub oo inside F reg point
  have geom := lift.graph away
  obtain ⟨cp,sub,c,fix,h,_,_⟩ := lift
  obtain ⟨T,ct,t0,ev⟩ := h.normal_observation cp c fix oi oo nest F dom sub inside
    reg curl obs tan mem H rep
  have prim := uniform_transport_primitive D cp c.continuous fix dom.oo.isClosed_compl
    isOpen_interior (inter_subset_right.trans sub)
  refine ⟨T,ct,t0,?_⟩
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
  filter_upwards [geom,sol,flux,ev,prim] with x gx sx nx ex pr w
  obtain ⟨Ψ,mov,r,img,chart⟩ := gx
  have fx (y) (hy : y ∉ interior K) : Ψ y = y := by
    rw [mov,fix x y (fun m => hy (sub m)),add_zero]
  let u := J (v x w)
  have hu := (sx w u).mpr rfl
  have nf := nx Ψ mov r (F w) (reg w).regular.localRegular (div w) (tan w) u hu
  have data := (sharp (v x w)).moved_exterior_current oo ax dom.co dom.oo sep r fx
    (reg w).regular.localRegular (curl w)
  obtain ⟨S,P,_,win,inc,sk,v',t⟩ :=
    r.recover_exterior o oo dom.oo dom.co inside fx cp sub (reg w).regular nf data
  obtain ⟨a,ma,base⟩ := background w
  obtain ⟨ζ,cz,kz,dz⟩ := pr Ψ mov r (I w) (ci w) (fun y m => (vac w y m).1)
  have so : range (movedPoint Ψ o) ⊆ interior S := by
    rintro _ ⟨q,rfl⟩
    apply inc
    rw [← Ψ.image_closure,o.closure_core_eq oo]
    exact mem_image_of_mem Ψ (.inr (mem_range_self q))
  have e := funext (ex w u hu Ψ S P r v' so chart t)
  rw [e,← chart]
  exact exterior_increment oo dom.co dom.oo cp fix mov r win inc sk img a ma base (agree w)
    (ci w) (fun y m => (vac w y m).2) hu v' t cz kz dz

end Persist.GraphMetric
end PlasmaLean.Circular.Construction.Flow
