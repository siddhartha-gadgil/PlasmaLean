/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphAxisAuditTrajectory

/-! # Rotation limits on the complete physical field lines -/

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

variable {B : Space → Space} {V : Set Space} {R z : ℝ → ℝ → ℝ} {ι : ℝ}

/-- Through every point there is a unique physical field line. A single
fixed polar lift computes the transform on all of them, in both limits
of physical time. The displacement `u` is the lifted change of azimuth. -/
def Measurement (B : Space → Space) (R z : ℝ → ℝ → ℝ) (ι : ℝ) : Prop :=
  Irrational ι ∧ 1/3 ≤ |ι| ∧
  ∃ Θ, PoloidalAngle R z (fun _ => 1) (fun _ => 0) Θ ∧
  ∀ θ φ : ℝ, let x := torusMap R z (θ,φ)
    (∃! γ : ℝ → Space, γ 0 = x ∧ IsFieldLine B γ) ∧
    ∀ γ : ℝ → Space, γ 0 = x → IsFieldLine B γ →
    ∃ u : ℝ → ℝ, u 0 = 0 ∧ Advances u (speed B x) ∧
      (∀ t, HasDerivAt u (speed B (γ t)) t) ∧
      (∀ t, γ t = torusMap R z (θ + u t * ι,φ + u t)) ∧
      Tendsto (fun t => (Θ (θ + u t * ι) (φ + u t) - Θ θ φ) / u t) atTop (𝓝 ι) ∧
      Tendsto (fun t => (Θ (θ + u t * ι) (φ + u t) - Θ θ φ) / u t) atBot (𝓝 ι)

theorem measurement (vac : VacuumField V B) (ins : range (torusMap R z) ⊆ V)
    (tor : FieldTorus B R z ι) (ir : Irrational ι) (r : Reading R z ι) :
    Measurement B R z ι := by
  obtain ⟨lo,Θ,h,_⟩ := r
  refine ⟨ir,lo,Θ,h,?_⟩
  intro θ φ x
  have cb := vac.contDiffOn.of_le (by norm_num : (1:WithTop ℕ∞) ≤ 2)
  have inv : ODEGlobal.LocallyInvariant B (range (torusMap R z)) := by
    intro a b γ ha hb start d t ht
    have reg (y) (hy : y ∈ range (torusMap R z)) :=
      cb.contDiffAt (vac.isOpen.mem_nhds (ins hy))
    exact (tor.mem_iff_of_trajectory reg d (show 0 ∈ Icc a b from ⟨ha,hb⟩) ht).mp start
  have mem : x ∈ range (torusMap R z) := mem_range_self (θ,φ)
  have uniq := (ODEGlobal.existsUnique_global vac.isOpen cb tor.isCompact_range_torusMap
    ins Subset.rfl inv mem).1
  refine ⟨uniq,?_⟩
  intro γ init line
  obtain ⟨u,zero,adv,du,sol⟩ := trajectory tor (cb.continuousOn.mono ins) θ φ
  have eq : γ = arc R z ι θ φ ∘ u := uniq.unique ⟨init,line⟩
    ⟨by rw [Function.comp_apply,zero,arc_zero],sol⟩
  subst γ
  exact ⟨u,zero,adv,du,fun _ => rfl,signed_reading h ι θ φ adv.turns,
    signed_reading h ι θ φ adv.reverse_turns⟩

/-- Both readings hold on the actual two nested tori. -/
theorem Pair.measurements {P : Poly} {s o : InteriorSeed P}
    (p : Pair s o B V) (vac : VacuumField V B) :
    ∃ R z S w, s.RealizedTorus B R z ∧ o.RealizedTorus B S w ∧
      Disjoint (range (torusMap R z)) (range (torusMap S w)) ∧
      range (torusMap R z) ⊆ V ∧ range (torusMap S w) ⊆ V ∧
      closure (core R z) ⊆ core S w ∧ range (torusMap R z) ⊆ core S w ∧
      core R z ⊂ core S w ∧ closure (core S w) ⊆ V ∧
      mirrorAxis ⊆ core R z ∧ mirrorAxis ⊆ core S w ∧
      Measurement B R z s.ι ∧ Measurement B S w o.ι ∧
      ∀ μ φ ψ : ℝ, 0 < μ →
        EmbeddedCurrentFreeTransform μ B {⟨R,z,s.ι,φ⟩,⟨S,w,o.ι,ψ⟩} 0 (1/3) := by
  obtain ⟨R,z,S,w,i,j,d,a,b,c,f,g,k,v,y,r,q,h⟩ := p
  exact ⟨R,z,S,w,i,j,d,a,b,c,f,g,k,v,y,measurement vac a i.field i.irr r,
    measurement vac b j.field j.irr q,h⟩

end Persist.GraphMetric.AxisAudit
end PlasmaLean.Circular.Construction.Flow
