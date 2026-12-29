/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphAxisAuditStraight
public import PlasmaLean.Design.CircularMovingGraphSolidSpine

/-! # The same slopes in the field equation and the winding limit -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow
open Set Filter Topology Fields MeasureTheory Real
open scoped Interval
open PolynomialField Vacuum Design.RationalStellarator Real Rotation
open Harmonic Axis Control Forms Contract CircleEquation
open PlasmaLean.Circular.CoilControl.Newton

open PhaseData Stress Metric Persist

namespace Persist.GraphMetric.AxisAudit

open CoilControl SmoothBoundary
open scoped Classical

open Fields.VacuumBoozer
open scoped RealInnerProductSpace


/-- Both collars are oriented by increasing geometric azimuth. -/
def Oriented {P : Poly} (s o : InteriorSeed P) (B : Space → Space) : Prop :=
  ∀ x ∈ s.collar ∪ o.collar, 0 < speed B x

/-- The sign is stable under the very same uniform value perturbations
as the two tori, after reducing the tube and the tolerance once. -/
theorem oriented_persistent {P : Poly} (sm : SmallInterior P) (hh : IsHarmonic P)
    (hp : Seed.Fits P) {a l : ℝ} (pa : 0 < a) (pl : 0 < l) {U : Set Space}
    (sub : {x | infDist x mirrorAxis < a} ⊆ U) :
    ∃ (s o : InteriorSeed P) (T : Set Space) (ε : ℝ),
      IsCompact T ∧ T ⊆ U ∧ mirrorAxis ⊆ interior T ∧
      s.collar ⊆ interior T ∧ o.collar ⊆ interior T ∧ Disjoint s.collar o.collar ∧
      0 < ε ∧ ∀ {V : Set Space} {F : Space → Space}, VacuumField V F → T ⊆ V →
        (∀ x ∈ T, ‖F x - (l • target P) x‖ < ε) → Pair s o F V ∧ Oriented s o F := by
  obtain ⟨δ,pδ,ok⟩ := speed_buffer hh hp pl
  let W := {x | infDist x mirrorAxis < min a δ}
  obtain ⟨s,o,T,ε,cp,tw,ax,si,so,dis,pe,go⟩ :=
    persistent sm hh hp (lt_min pa pδ) pl (show W ⊆ W from Subset.rfl)
  have low (x) (hx : x ∈ T) : infDist x mirrorAxis < a ∧ infDist x mirrorAxis < δ :=
    lt_min_iff.mp (tw hx)
  refine ⟨s,o,T,min ε δ,cp,fun x hx => sub (low x hx).1,ax,si,so,dis,lt_min pe pδ,?_⟩
  intro V F vac inc close
  refine ⟨go vac inc (fun x hx => (lt_min_iff.mp (close x hx)).1),?_⟩
  intro x hx
  have mem : x ∈ T := interior_subset (union_subset si so hx)
  exact ok x (low x mem).2 _ (lt_min_iff.mp (close x mem)).2

/-- The orientation can be fixed before requesting the circles. -/
theorem prepare_oriented {i o : CurvedFace} {l μ τ : ℝ} {P : Poly}
    (extra : ReferenceInterior i o l μ τ) (hx : i.X = target P) (pl : 0 < l) :
    ∃ (Q : Poly), IsHarmonic Q ∧ Seed.Fits Q ∧
    ∃ (s t : InteriorSeed Q) (S : Set Space) (ε : ℝ),
      IsCompact S ∧ S ⊆ core i.R i.z ∧ 0 < ε ∧
      ∀ {K : Set Space} {n : ℕ} {j : Jet K n} {A B D E : AnglePoint → Space}
        (v : TraceVacuum l j A B D E) (H : Space → Space),
        VacuumField (core v.R v.z) v.F → S ⊆ core v.R v.z →
        (∀ y ∈ S, ‖v.F y - (l • target P) y‖ < ε ∧
          ‖fderiv ℝ v.F y - fderiv ℝ (l • target P) y‖ < ε) →
        Pair s t (v.field H) (core v.R v.z) ∧ Oriented s t (v.field H) := by
  obtain ⟨Q,eq,hh,fit,sm,_,pa,sub⟩ := extra.2.1
  obtain ⟨s,t,S,ε,cp,inside,_,_,_,_,pe,go⟩ := oriented_persistent sm hh fit pa pl sub
  refine ⟨Q,hh,fit,s,t,S,ε,cp,inside,pe,?_⟩
  intro K n j A B D E v H vac inc close
  apply go (v.vacuum_field_core H vac) inc
  intro y hy
  rw [TraceVacuum.field,piecewise_eq_of_mem _ _ _ (inc hy),← eq,hx]
  exact (close y hy).1


/-- Both parametrizations solve the straight-coordinate equation with
positive speed. The angle limits are for every physical field line on
those same parametrizations, in both time directions. -/
theorem CenteredPair.slopes {P : Poly} {s o : InteriorSeed P}
    {B : Space → Space} {U : Set Space}
    (f : CenteredPair s o B U) (vac : VacuumField U B) (pos : Oriented s o B) :
    ∃ R z S w, Solid.Centered R z ∧ Solid.Centered S w ∧
      s.RealizedTorus B R z ∧ o.RealizedTorus B S w ∧
      Disjoint (range (torusMap R z)) (range (torusMap S w)) ∧
      range (torusMap R z) ⊆ U ∧ range (torusMap S w) ⊆ U ∧
      closure (core R z) ⊆ core S w ∧ range (torusMap R z) ⊆ core S w ∧
      core R z ⊂ core S w ∧ closure (core S w) ⊆ U ∧
      mirrorAxis ⊆ core R z ∧ mirrorAxis ⊆ core S w ∧
      Straight B R z s.ι ∧ Straight B S w o.ι ∧
      Measurement B R z s.ι ∧ Measurement B S w o.ι ∧
      ZeroPeriod (torusMap R z) B ∧ ZeroPeriod (torusMap S w) B ∧
      ∀ μ φ ψ : ℝ, 0 < μ →
        EmbeddedCurrentFreeTransform μ B {⟨R,z,s.ι,φ⟩,⟨S,w,o.ι,ψ⟩} 0 (1/3) := by
  obtain ⟨R,z,S,w,a₀,b₀,i,j,d,a,b,c,h,g,k,v,y,r,q,cur⟩ := f
  refine ⟨R,z,S,w,a₀,b₀,i,j,d,a,b,c,h,g,k,v,y,
    straight i.field i.analytic (fun x hx => pos x (.inl (i.inside hx))),
    straight j.field j.analytic (fun x hx => pos x (.inr (j.inside hx))),
    measurement vac a i.field i.irr r,measurement vac b j.field j.irr q,?_,?_,cur⟩
  · intro φ
    change meridional (torusMap R z) B φ = 0
    rw [period i.field i.emb φ]
    have e := (cur 1 φ 0 one_pos).current_le ⟨R,z,s.ι,φ⟩ (mem_insert _ _)
    change |poloidalCirculation B R z φ / 1| ≤ 0 at e
    simpa only [div_one] using abs_nonpos_iff.mp e
  · intro ψ
    change meridional (torusMap S w) B ψ = 0
    rw [period j.field j.emb ψ]
    have e := (cur 1 0 ψ one_pos).current_le ⟨S,w,o.ι,ψ⟩ (mem_insert_of_mem _ (mem_singleton _))
    change |poloidalCirculation B S w ψ / 1| ≤ 0 at e
    simpa only [div_one] using abs_nonpos_iff.mp e

end Persist.GraphMetric.AxisAudit
end PlasmaLean.Circular.Construction.Flow
