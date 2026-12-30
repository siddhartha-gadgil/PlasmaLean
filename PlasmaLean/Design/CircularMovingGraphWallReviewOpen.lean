/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphWallReviewPath
public import PlasmaLean.Design.CircularMovingGraphWallFiniteReviewCells

/-! # The open material regions and the measurable partition -/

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

open PhaseData
open CoilControl CoilControl.SmoothBoundary
open Fields.QSRank
open scoped RealInnerProductSpace
namespace GraphMetric

open CurvedFace Frequency
open scoped ContDiff

namespace WallPath
variable {B V : Space → Space} {x : Space}

variable {i o : CurvedFace} {Ψ : Space ≃ₜ Space}
    {U J D K W : Set Space} {l μ p q b C : ℝ} {j : Jet K 0}
    {A M G F : Map3} {H : Space → Space}
    {v : TraceVacuum l j A M G F} (u : WallData v H μ p q b i o U J D W Ψ C)

variable {X Y : Space → Space} {f g : Label} {Φ : ℝ → Space ≃ₜ Space}

namespace Review
open Nonlinear Nonlinear.Endpoint

/-- The choice of which cell owns a pressure sheet is immaterial to volume. -/
theorem delete_sheet (i : CurvedFace) (oi : i.Outward (core i.R i.z)) (reg : RegularMove Ψ)
    {P Q : Set Space} (ei : Ψ '' core i.R i.z = P) :
    Q \ P =ᵐ[volume] Q \ closure P := by
  have c : ContDiff ℝ 1 (movedPoint Ψ i) :=
    (reg.smooth.of_le (by norm_num : (1:WithTop ℕ∞) ≤ 15)).comp i.ak.contDiff
  have a : ∀ᵐ y ∂volume, y ∉ range (movedPoint Ψ i) := by
    apply ae_iff.mpr; simpa only [not_not,ofPred_mem_eq] using graph_range_null c.differentiable_one
  have cl : closure P = P ∪ range (movedPoint Ψ i) := by
    rw [← ei,← Ψ.image_closure,i.closure_core_eq oi,image_union,← range_comp]
    rfl
  filter_upwards [a] with x hx
  rw [cl]
  exact ⟨fun h => ⟨h.1,fun m => m.elim h.2 hx⟩,fun h => ⟨h.1,fun m => h.2 (Or.inl m)⟩⟩

/-- Every point in the complement of the open plasma lies in the closure
of the exterior, by the outward normal deformation. -/
theorem regular_compl (i : CurvedFace) (oi : i.Outward (core i.R i.z)) :
    (core i.R i.z)ᶜ ⊆ closure (interior (core i.R i.z)ᶜ) := by
  obtain ⟨V,c,h,_⟩ := carrier i 1 isClosed_empty (by simp)
  intro x hx
  have a := h.outside c.continuous oi _ (subset_closure hx)
  have t : Tendsto (fun s : ℝ => (s,x)) (𝓝[>] (0:ℝ)) (𝓝 (0,x)) :=
    (tendsto_id.mono_left nhdsWithin_le_nhds).prodMk_nhds tendsto_const_nhds
  have u : Tendsto (fun s : ℝ => x + s • V x) (𝓝[>] (0:ℝ)) (𝓝 x) := by
    simpa using (show Continuous (fun s : ℝ => x + s • V x) by fun_prop).continuousAt
      (x := 0) |>.continuousWithinAt (s := Ioi 0) |>.tendsto
  apply mem_closure_of_tendsto u
  filter_upwards [t.eventually a,eventually_mem_nhdsWithin] with s p b
  exact p (subset_closure hx) b

theorem open_closure (i : CurvedFace) (oi : i.Outward (core i.R i.z))
    {P Q : Set Space} (ei : Ψ '' core i.R i.z = P) (o : IsOpen Q) :
    closure (Q \ P) = closure (Q \ closure P) := by
  have c : Pᶜ ⊆ closure (interior Pᶜ) := by
    rw [← ei,← image_compl_eq Ψ.bijective,← Ψ.image_interior,← Ψ.image_closure]
    exact image_mono (regular_compl i oi)
  rw [interior_compl] at c
  exact Subset.antisymm (closure_minimal (fun _ hx => o.inter_closure ⟨hx.1,c hx.2⟩)
    isClosed_closure) (closure_mono (fun _ hx => ⟨hx.1,fun m => hx.2 (subset_closure m)⟩))

end Review

end WallPath
end GraphMetric
end Persist
end PlasmaLean.Circular.Construction.Flow
