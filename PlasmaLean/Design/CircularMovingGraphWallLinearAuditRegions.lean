/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphWallLinearAuditCollar

/-! # The two plasma regions have magnetic defining functions -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow
open Set Filter Topology Fields MeasureTheory Real
open scoped Interval
open PolynomialField Vacuum Design.RationalStellarator Real Rotation
open Harmonic Axis Control Forms Contract CircleEquation
open PlasmaLean.Circular.CoilControl.Newton

namespace Persist.GraphMetric
open PhaseData Frequency CoilControl CoilControl.SmoothBoundary CurvedFace
open scoped RealInnerProductSpace ContDiff
open Fields.QSRank
namespace WallLinear
open WallClose

namespace Audit

variable {i o : CurvedFace} {Ψ : Space ≃ₜ Space}
    {U V D K W : Set Space} {l μ p q b C : ℝ} {j : Jet K 0}
    {A B G F : Map3} {H : Space → Space}
    {v : TraceVacuum l j A B G F}
    (u : WallData v H μ p q b i o U V D W Ψ C)


include u

theorem core_collar : ∃ d, Collar (Core v) v.F d := by
  have z := (both_sides u.ref.oi u.inner).1
  obtain ⟨d,c,_,p,r⟩ := defining u.reg z isClosed_empty (by simp)
  refine ⟨d,c,fun x h => p x (interior_subset h),?_⟩
  have t : Tangent Ψ i v.F := by
    intro q
    rw [u.first,v.trace₁]
    exact v.tangent₁ q
  have f : frontier (Core v) ⊆ range (movedPoint Ψ i) := by
    rw [Core,← u.inner,← Ψ.image_frontier]
    change _ ⊆ range (Ψ ∘ i.toTestFace.map)
    rw [range_comp]
    exact image_mono (frontier_core u.ref.oi)
  intro x hx
  obtain ⟨q,rfl⟩ := f hx
  exact r.edge u.reg z c (by norm_num) (WallPath.inner_side v) t q hx
    (Eventually.of_forall fun _ h => by rwa [v.dom.oi.interior_eq])

theorem shell_collar : ∃ d, Collar (Middle v) v.G d := by
  have z := (both_sides u.ref.oi u.inner).2
  have y := (both_sides u.ref.oo u.outer).1
  apply joint_depth u.reg (WallPath.middle_side u) z y isOpen_interior v.dom.oo
    _ _ (face_separation u).2.2
  · rw [Set.sdiff_eq,interior_inter,v.dom.oo.interior_eq,inter_comm]
  · rw [← u.outer,← u.inner,← image_sdiff Ψ.injective,← Ψ.image_frontier]
    change _ ⊆ range (Ψ ∘ i.toTestFace.map) ∪ range (Ψ ∘ o.toTestFace.map)
    rw [range_comp,range_comp,← image_union]
    exact image_mono (frontier_shell u.ref.oi u.ref.oo)
  · intro q
    rw [u.first,v.trace₂]
    exact v.tangent₂ q
  · intro q
    rw [u.last,v.trace₃]
    exact v.tangent₃ q
  · rintro _ ⟨q,rfl⟩
    rw [← u.outer]
    refine mem_image_of_mem _ (u.ref.nest ?_)
    rw [i.closure_core_eq u.ref.oi]
    exact Or.inr (mem_range_self q)
  rintro _ ⟨q,rfl⟩
  rw [interior_compl,← u.inner,← Ψ.image_closure,movedPoint,mem_compl_iff,
    Ψ.injective.mem_set_image]
  exact fun h => pathComponentIn_subset (u.ref.nest h) (mem_range_self q)

end Audit
end WallLinear
end Persist.GraphMetric
end PlasmaLean.Circular.Construction.Flow
