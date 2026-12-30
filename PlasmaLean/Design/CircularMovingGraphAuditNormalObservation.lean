/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphAuditNormalOperator

public import PlasmaLean.Design.CircularMovingGraphTraceOperator
public import PlasmaLean.Design.CircularMovingGraphExteriorOperator
public import PlasmaLean.Design.CircularMovingGraphTangentOperator
public import PlasmaLean.Design.CircularMovingGraphFixedIncident

/-! # Exterior trace for the normal lift -/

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
theorem ShiftEnergy.normal_observation (h : ShiftEnergy i o 19 D L)
    (cp : IsCompact L) (c : ContDiff ℝ 15 (fun p : SurfacePair × Space => D p.1 p.2))
    (fix : ∀ t x, x ∉ L → D t x = 0)
    (oi : i.Outward (core i.R i.z)) (oo : o.Outward (core o.R o.z))
    (nest : closure (core i.R i.z) ⊆ core o.R o.z)
    (F : G → Space → Space)
    {K U V : Set Space} (dom : Stress.StackDomains i.R i.z o.R o.z U V K)
    (sub : L ⊆ interior K) (inside : closure (core o.R o.z) ⊆ interior K)

    (reg : ∀ w, Reference19 (core o.R o.z)ᶜ (interior K) (F w))
    (curl : ∀ w x, x ∈ (core o.R o.z)ᶜ ∩ interior K → fieldCurl (F w) x = 0)
    (obs : ∀ q, ∃ R : G →L[ℝ] Space, ∀ w, R w = F w (o.toTestFace.map q))
    (tan : ∀ w q, ∃ y, fderiv ℝ o.toTestFace.map q y = F w (o.toTestFace.map q))
    (mem : ∀ w, MemLp (F w) 2 (volume.restrict ((core o.R o.z)ᶜ ∩ L)))
    (H : G →L[ℝ] ShellL2 (core o.R o.z)ᶜ)
    (rep : ∀ w, H w = (graphLoad_mem cp (mem w)).toLp (L.indicator (F w))) :
    ∃ T : SurfacePair → G →L[ℝ] VectorModes, ContDiffAt ℝ 1 T 0 ∧
      (∀ w q, vectorEval (s := 18) (by norm_num) q (T 0 w) = F w (o.toTestFace.map q)) ∧
      ∀ᶠ x in 𝓝 (0 : SurfacePair), ∀ w u, WeakCorrection D (core o.R o.z)ᶜ (F w) x u →
      ∀ (Ψ : Space ≃ₜ Space) (S : Set Space) (P : Space → Space),
      RegularMove Ψ → PhysicalRegion (Ψ '' (core o.R o.z)ᶜ) S (transported Ψ (F w + u.val)) P →
      range (movedPoint Ψ o) ⊆ interior S → movedPoint Ψ o = o.normalChart (synthesis 19 x.2) →
      (∀ q, ⟪P (movedPoint Ψ o q),movedNormal Ψ o q⟫ = 0) →
      ∀ q, vectorEval (s := 18) (by norm_num) q (T x w) = P (movedPoint Ψ o q) := by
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
  have mo : range o.toTestFace.map ⊆ closure (core o.R o.z) := by
    rw [o.closure_core_eq oo]
    exact subset_union_right
  have inc : range o.toTestFace.map ⊆ (core o.R o.z)ᶜ ∩ interior K :=
    fun _ m => ⟨fun e => pathComponentIn_subset e m,inside (mo m)⟩
  have weak : WeakCross o i (core o.R o.z)ᶜ := weak_cross_exterior o i oo ax dom.co
  have rule := (stack_face_rules i o oi oo dom.ci dom.co nest).2.2.2
  obtain ⟨T,ct,t0,ev⟩ := normal_trace_operator o F rule (fun w => (reg w).regular.localRegular)
    inc curl J (fun z => (sharp z).realized weak sep) sharp v cv zv
    (ContinuousLinearMap.snd ℝ _ _) (fun e => tangent_operator o e F reg inc obs) tan
  refine ⟨T,ct,t0,?_⟩
  filter_upwards [sol,ev] with x sx ex w u hu
  rw [(sx w u).mp hu]
  exact ex w

end Persist.GraphMetric
end PlasmaLean.Circular.Construction.Flow
