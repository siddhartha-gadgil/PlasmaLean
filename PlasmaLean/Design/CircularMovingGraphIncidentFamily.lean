/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphExteriorIncrement

/-! # A uniform family of realized exterior responses -/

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
theorem ShiftEnergy.incident_family (h : ShiftEnergy i o 19 D L)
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
    (physical : ∀ᶠ x in 𝓝 (0 : SurfacePair), ∀ w,
      ∃ (Ψ : Space ≃ₜ Space) (S : Set Space) (P : Space → Space)
        (u : gradientSpace (core o.R o.z)ᶜ),
        (∀ y, Ψ y = y + D x y) ∧ RegularMove Ψ ∧ L ⊆ interior S ∧
        closure (Ψ '' core o.R o.z) ⊆ interior S ∧ S ⊆ interior K ∧
        Ψ '' core o.R o.z = pathComponentIn (range (movedPoint Ψ o))ᶜ (circle 0) ∧
        movedPoint Ψ o = o.chart (synthesis 19 x.2) ∧
        WeakCorrection D (core o.R o.z)ᶜ (F w) x u ∧
        PhysicalRegion (Ψ '' (core o.R o.z)ᶜ) S (transported Ψ (F w + u.val)) P ∧
        ∀ q, ⟪P (movedPoint Ψ o q),movedNormal Ψ o q⟫ = 0) :
    ∃ T : SurfacePair → G →L[ℝ] VectorModes, ContDiffAt ℝ 1 T 0 ∧
      (∀ w q, vectorEval (s := 18) (by norm_num) q (T 0 w) = F w (o.toTestFace.map q)) ∧
      ∀ᶠ x in 𝓝 (0 : SurfacePair), ∀ w, ExteriorTrace l (j w) (o.chart (synthesis 19 x.2))
        (fun q => vectorEval (s := 18) (by norm_num) q (T x w)) := by
  obtain ⟨T,ct,t0,ev⟩ := h.exterior_observation cp c fix oi oo nest F dom sub inside po
    reg curl obs tan mem H rep
  have prim := uniform_transport_primitive D cp c.continuous fix dom.oo.isClosed_compl
    isOpen_interior (inter_subset_right.trans sub)
  refine ⟨T,ct,t0,?_⟩
  filter_upwards [physical,ev,prim] with x ph ex pr w
  obtain ⟨Ψ,S,P,u,mov,r,win,inc,sk,img,chart,sol,v,t⟩ := ph w
  obtain ⟨a,ma,base⟩ := background w
  obtain ⟨ζ,cz,kz,dz⟩ := pr Ψ mov r (I w) (ci w) (fun y m => (vac w y m).1)
  have so : range (movedPoint Ψ o) ⊆ interior S := by
    rintro _ ⟨q,rfl⟩
    apply inc
    rw [← Ψ.image_closure,o.closure_core_eq oo]
    exact mem_image_of_mem Ψ (.inr (mem_range_self q))
  have e := funext (ex w u sol Ψ S P r v so chart t)
  rw [e,← chart]
  exact exterior_increment oo dom.co dom.oo cp fix mov r win inc sk img a ma base (agree w)
    (ci w) (fun y m => (vac w y m).2) sol v t cz kz dz

end Persist.GraphMetric
end PlasmaLean.Circular.Construction.Flow
