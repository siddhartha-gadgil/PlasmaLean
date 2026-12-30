/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedPassageRiceEulerSwitch

/-! # Every nontangent crossing changes side in a simple direction -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
open Fields MeasureTheory Set Filter Topology Metric
open Bath.Burn Bath.Burn.Rel
open scoped NNReal ENNReal ContDiff RealInnerProductSpace

open Layer
namespace Matched

open PhaseData CoilControl CoilControl.SmoothBoundary CurvedFace Dilute.FirstFlux
open Fields.QSRank Vacuum RelBackground
open scoped Classical

namespace Resolved
open Kernel Flight Flight.Species Rel.Mild MaxwellGroup
open Rel.Kernel.Local.Reaction (Parameters Activation)
open Rel.Transfer (Sensors)
open Rel.Transfer.Sensors (shift)
open scoped Interval

open Pulse SheetRun Column
open Pulse.Discrepancy Pulse.Discrepancy.Exterior Pulse.Discrepancy.Comparison
open Pulse.Exterior Mollifier
variable {τ β c ε M w Λ L F : ℝ} {v : Device τ β}
    {x : Zone v.a c 1} {y : Zone v.a c 0.9} {rate : Fin 6 → ℝ → ℝ}
    {S : ℝ → Ray.MatrixField} {u : Traces v} {J : Gaps u}
    {W : Set Space} {hi : Rel.Collision.A+7000 ≤ F}
    {b : Family J x (Spatial.chargeUnit ε) M 10} {a : Space} {z : ℝ → Space → Cell}

open Forms Contract

open Mild.Pulse.Spatial Cuts Bath.Burn.Retain
open Burn.Operating hiding I Layer SpatialLedger SpatialErrors
variable {α : Fin 6 → ℝ} {d : BalancedPulse b W S w Λ L F hi (fun i t => α i/t^3)}

variable {A D : Set Space} {i : Fin 4} {n : Space} {ℓ : ℝ}
open Gross.Tree.Kinetic
namespace Orbit.Magnetic.Passage

namespace Rice
open Gross Gross.Tree Gross.Transition
open CoilControl.Newton Sheet
open scoped Classical
variable {X : Gross.Angle → Space} {R Z : ℝ → ℝ → ℝ} {σ : ℝ}

namespace Encounter
variable {Y : SI.System W} {P : Measure Kinetic.Book} {z : Kinetic.Book}
    {t : ℝ} {f : ℝ → Space} {v₀ : Space}

def Turns (A : Set Space) : Prop :=
  ∀ {f : ℝ → Space} {v : Space} {t : ℝ}, HasDerivAt f v t → f t ∈ frontier A →
    ¬ Tangent A t (f t) v → Out A f t ∨ Inward A f t

open Grazing

theorem local_turn (p : HasDerivAt f v₀ t)
    (k : ¬ Tangent A t (f t) v₀)
    (e : OpenPartialHomeomorph Space PlaneCoord)
    (a : f t ∈ e.source) (b : (e (f t)).2 = 0)
    (j : ∀ x ∈ e.source, x ∈ frontier A ↔ (e x).2 = 0)
    (s : (∀ᶠ x in 𝓝 (f t), x ∈ A ↔ 0 < (e x).2) ∨
      (∀ᶠ x in 𝓝 (f t), x ∈ A ↔ (e x).2 < 0))
    (d : DifferentiableAt ℝ e (f t)) (r : DifferentiableAt ℝ e.symm (e (f t))) :
    Out A f t ∨ Inward A f t := by
  let w := fderiv ℝ e (f t) v₀
  let F := e ∘ f
  have u : HasDerivAt F w t := d.hasFDerivAt.comp_hasDerivAt t p
  have m : HasDerivAt (fun s => (F s).2) w.2 t :=
    (ContinuousLinearMap.snd ℝ (ℝ × ℝ) ℝ).hasFDerivAt.comp_hasDerivAt t u
  refine switch m b ?_ ?_ ?_
  · intro z
    apply k
    let G := fun s => ((F s).1, (0:ℝ))
    have l : HasDerivAt (fun s => (F s).1) w.1 t :=
      (ContinuousLinearMap.fst ℝ (ℝ × ℝ) ℝ).hasFDerivAt.comp_hasDerivAt t u
    have m : HasDerivAt G w t := by
      have n := l.prodMk (hasDerivAt_const t (0:ℝ))
      rwa [show (w.1,(0:ℝ)) = w from Prod.ext rfl z.symm] at n
    have c : G t = e (f t) := Prod.ext rfl b.symm
    have a' : HasDerivAt f (fderiv ℝ e.symm (e (f t)) w) t := by
      apply (r.hasFDerivAt.comp_hasDerivAt t u).congr_of_eventuallyEq
      filter_upwards [p.continuousAt.eventually (e.open_source.eventually_mem a)] with x i
      exact (e.left_inv i).symm
    have r' : HasFDerivAt e.symm (fderiv ℝ e.symm (e (f t))) (G t) := c.symm ▸ r.hasFDerivAt
    refine ⟨e.symm ∘ G,by rw [Function.comp_apply,c,e.left_inv a],
      ?_,?_⟩
    · exact (a'.unique p) ▸ (r'.comp_hasDerivAt t m)
    have k : G t ∈ e.target := by rw [c]; exact e.map_source a
    filter_upwards [m.continuousAt.eventually (e.open_target.eventually_mem k)] with x i
    apply (j _ (e.map_target i)).mpr
    rw [e.right_inv i]
  · filter_upwards [p.continuousAt.eventually (e.open_source.eventually_mem a)] with s v
    exact j _ v
  exact s.imp p.continuousAt.eventually p.continuousAt.eventually

theorem turns_torus (e : EmbeddedTorus R Z)
    (cp : IsCompact (closure (PhaseData.core R Z))) (ne : (PhaseData.core R Z).Nonempty) :
    Turns (PhaseData.core R Z) := by
  have cl := e.periodicTorus.isCompact_range_torusMap.isClosed
  have conn := isPreconnected_range e.periodicTorus.continuous_torusMap
  have op : IsOpen (PhaseData.core R Z) := cl.isOpen_compl.pathComponentIn _
  have off : ∀ x ∈ PhaseData.core R Z, x ∉ Set.range (Forms.torusMap R Z) :=
    fun _ hx => pathComponentIn_subset hx
  have fr : frontier (PhaseData.core R Z) ⊆ Set.range (Forms.torusMap R Z) := component_frontier cl _
  obtain ⟨one,two⟩ := Lorentz.both_sides conn op ne (by
    by_contra! empty
    exact cp.ne_univ (by simpa using congrArg (fun s : Set Space => sᶜ) empty))
    off fr (fun x hx => by
      obtain ⟨g,m,h,_⟩ := e.flatten hx
      exact ⟨g,m,h⟩)
  have eq : frontier (PhaseData.core R Z) = Set.range (Forms.torusMap R Z) :=
    Subset.antisymm fr fun _ i => ⟨one i,fun j => off _ (interior_subset j) i⟩
  intro f v t p m h
  obtain ⟨a,b,c,d,r⟩ := e.flatten (fr m)
  exact local_turn p h a b ((c _ b).mp (fr m)) (eq.symm ▸ c)
    (Lorentz.oriented_side op off fr one two a b c (fr m))
    (d.differentiableAt (by norm_num)) (r.differentiableAt (by norm_num))

end Encounter

end Rice
end Orbit.Magnetic.Passage
end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
