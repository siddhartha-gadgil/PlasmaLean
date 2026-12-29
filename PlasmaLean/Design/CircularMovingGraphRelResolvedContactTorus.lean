/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedContactFlat

/-! # Differentiable contacts with marked toroidal boundaries -/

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

open Mild.Pulse.Spatial Cuts Bath.Burn.Retain
open Burn.Operating hiding I Layer SpatialLedger SpatialErrors
open Gross.Tree.Kinetic
open MeasureTheory.Measure
namespace Grazing
variable {W D A : Set Space} {y : SI.System W} {i : Fin 4} {z : Book} {P : Measure Book}
    {T : Set ℝ} {δ a b t : ℝ}

variable {f g : ℝ → Space} {v : Space}

open Forms
variable {R Z : ℝ → ℝ → ℝ}

theorem torus (e : EmbeddedTorus R Z)
    (cp : IsCompact (closure (core R Z))) (ne : (core R Z).Nonempty) :
    Along (core R Z) := by
  have cl := e.periodicTorus.isCompact_range_torusMap.isClosed
  have conn := isPreconnected_range e.periodicTorus.continuous_torusMap
  have op : IsOpen (core R Z) := cl.isOpen_compl.pathComponentIn _
  have off : ∀ x ∈ core R Z, x ∉ range (torusMap R Z) :=
    fun _ hx => pathComponentIn_subset hx
  have fr : frontier (core R Z) ⊆ range (torusMap R Z) := component_frontier cl _
  obtain ⟨one,two⟩ := Lorentz.both_sides conn op ne (by
    by_contra! empty
    exact cp.ne_univ (by simpa using congrArg (fun s : Set Space => sᶜ) empty))
    off fr (fun x hx => by
      obtain ⟨g,m,h,_⟩ := e.flatten hx
      exact ⟨g,m,h⟩)
  have eq : frontier (core R Z) = range (torusMap R Z) :=
    Subset.antisymm fr fun _ i => ⟨one i,fun j => off _ (interior_subset j) i⟩
  intro t f v p m h
  obtain ⟨a,b,c,d,r⟩ := e.flatten (fr m)
  exact along_chart p h a b ((c _ b).mp (fr m)) (eq.symm ▸ c)
    (Lorentz.oriented_side op off fr one two a b c (fr m))
    (d.differentiableAt (by norm_num)) (r.differentiableAt (by norm_num))

theorem scaled (a : Along A) (p : 0 < δ) : Along (Gross.region A δ) := by
  let H : Space ≃ₜ Space := Homeomorph.smulOfNeZero δ p.ne'
  have e : Gross.region A δ = H '' A := rfl
  rw [e]
  intro t f v h k z
  rw [← H.image_frontier] at k
  have m {x : Space} {B : Set Space} (q : x ∈ H '' B) : H.symm x ∈ B := by
    obtain ⟨y,i,rfl⟩ := q
    rwa [H.symm_apply_apply]
  have j : H.symm (f t) ∈ frontier A := m k
  have q : ∀ᶠ s in 𝓝 t, H.symm (f s) ∈ closure A := by
    filter_upwards [z] with s i
    rw [← H.image_closure] at i
    exact m i
  obtain ⟨g,c,d,r⟩ := a (h.const_smul δ⁻¹) j q
  refine ⟨δ • g,?_,?_,?_⟩
  · rw [Pi.smul_apply,c]
    exact H.apply_symm_apply _
  · have w := d.const_smul δ
    rwa [smul_inv_smul₀ p.ne'] at w
  filter_upwards [r] with s m
  rw [← H.image_frontier]
  exact mem_image_of_mem H m

end Grazing

end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
