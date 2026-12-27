/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphIncidentBounds
public import PlasmaLean.Design.CircularMovingGraphOrientation

/-! # Exterior traces from pointwise bounded reference families -/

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
theorem pointwise_incident_family (i o : CurvedFace) (pi : ∀ a b, 0 < i.R a b)
    (po : ∀ a b, 0 < o.R a b) {K U V : Set Space}
    (dom : Stress.StackDomains i.R i.z o.R o.z U V K)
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
      ∀ᶠ x in 𝓝 (0 : SurfacePair), ∀ w, ExteriorTrace l (j w) (o.chart (synthesis 19 x.2))
        (fun q => vectorEval (s := 18) (by norm_num) q (T x w)) := by
  obtain ⟨D,L,cp,sub,_,c,fix,_,away,shift,ev⟩ :=
    i.damped_domains o (n := 15) (s := 19) (by norm_num) le_rfl pi po dom oi oo nest inside
  have h : ShiftEnergy i o 19 D L := ⟨away,shift⟩
  obtain ⟨obs,mem,H,rep⟩ := incident_bounds cp sub oo inside F reg point
  refine h.realized_incident_family cp c fix oi oo nest F dom sub inside po reg curl obs tan mem
    H rep j I ci vac agree background div ?_
  filter_upwards [ev,graph_orientation D cp (c.of_le (by norm_num)) fix] with x ex ox
  obtain ⟨Ψ,mov,_,_,_,co,_,eo,_⟩ := ex
  have eq : ⇑Ψ = fun y => y + D x y := funext mov
  have mo : movedPoint Ψ o = o.chart (synthesis 19 x.2) := funext co
  refine ⟨Ψ,mov,⟨?_,?_,?_⟩,?_,mo⟩
  · rw [eq]
    exact contDiff_id.add (c.comp (contDiff_const.prodMk contDiff_id))
  · rw [eq]
    exact fun y => (ox y).1
  · rw [eq]
    exact fun y => (ox y).2
  · rw [mo,o.chart_eq po]
    exact eo

end Persist.GraphMetric
end PlasmaLean.Circular.Construction.Flow
