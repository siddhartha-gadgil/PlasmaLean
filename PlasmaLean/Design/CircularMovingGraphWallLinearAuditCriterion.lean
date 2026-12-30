/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphWallLinearAuditJoin

/-! # The form domain given separate bounded interior approximation -/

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

variable {ρ σ γ : ℝ}
    (s : ShiftCompletion (mass i o Ψ v ρ σ) (action u γ) 1)

/-- A pair of uniformly bounded graph approximations with independent
interior supports yields a state in the form domain. -/
theorem interior_range (pm : 0 < μ) (pp : 0 < p) (pq : 0 < q) (pg : 0 < γ)
    (hr : 0 < ρ) (hs : 0 < σ) {w : Dilation.KineticSpace v}
    (a : InteriorApprox (Core v) v.F (coreField v ρ w))
    (b : InteriorApprox (Middle v) v.G (shellField v σ w)) :
    w ∈ range s.j := by
  obtain ⟨I,M,c,t⟩ := a
  obtain ⟨J,N,d,m⟩ := b
  have z n := interior_motion u (c n).1 (d n).1 (c n).2.1 (d n).2.1
  let y (n : ℕ) : Motion i o Ψ := ⟨(0,0,I n,J n),show PlasmaMotion i o Ψ 0 0 (I n) (J n)
    from ⟨(c n).1,(d n).1,(z n).first,(z n).inner,(z n).outer⟩⟩
  obtain ⟨L,h⟩ := interior_cost u s pm pp pq pg hr hs M N
  have bound : ∀ᶠ n in atTop, ‖s.i (y n)‖ ≤ L := Eventually.of_forall fun n =>
    h (y n) (z n) (c n).2.2.1 (c n).2.2.2.1 (c n).2.2.2.2
      (d n).2.2.1 (d n).2.2.2.1 (d n).2.2.2.2
  obtain ⟨x,_,l,ne,p,tend⟩ := bounded_cluster bound
  refine ⟨x,mass_ext hr hs ?_ ?_⟩
  · have ae : ∀ᵐ y ∂volume.restrict (Core v), y ∈ interior (Core v) := by
      rw [show interior (Core v) = Core v from v.dom.oi.interior_eq]
      exact ae_restrict_mem v.dom.oi.measurableSet
    exact physical_limit v.dom.ci ae p (fun n => (c n).1.continuous) t tend
      ((coreField v ρ).comp s.j) (fun n => by
        rw [ContinuousLinearMap.comp_apply,s.lift,core_mass hr]
        rfl)
  have ae := middle_ae i u.ref.oi u.reg u.inner v.dom.oi v.dom.oo
  exact physical_limit (cp_middle v) ae p (fun n => (d n).1.continuous) m tend
    ((shellField v σ).comp s.j) (fun n => by
      rw [ContinuousLinearMap.comp_apply,s.lift,shell_mass hs]
      rfl)

/-- The only approximation input is now local to one volume at a time,
with zero normal trace, no vacuum and no interface matching. -/
theorem domain_of_local (pm : 0 < μ) (pp : 0 < p) (pq : 0 < q) (pg : 0 < γ)
    (hr : 0 < ρ) (hs : 0 < σ)
    (a : ApproximatesZero (Core v) v.F) (b : ApproximatesZero (Middle v) v.G) :
    range s.j = {w | Intrinsic v i o Ψ ρ σ w} := by
  obtain ⟨r⟩ := evolution u s pm pp pq pg hr hs
  refine Subset.antisymm (domain_necessary u s r pm pg hr hs) ?_
  intro w h
  obtain ⟨x,i,o⟩ := subtract_lift u s pm pp pq pg hr hs h
  obtain ⟨z,e⟩ := interior_range u s pm pp pq pg hr hs (a _ i) (b _ o)
  exact ⟨z+x,by rw [map_add,e,sub_add_cancel]⟩

end Audit
end WallLinear
end Persist.GraphMetric
end PlasmaLean.Circular.Construction.Flow
