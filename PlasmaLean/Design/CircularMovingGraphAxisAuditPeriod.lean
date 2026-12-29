/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphAxisAuditMeasurement

/-! # The physical meridional periods on the same invariant tori -/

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

/-- The contract uses a centred section interval. The stress formula uses
the section starting at zero. These give exactly the same integral. -/
theorem period (tor : FieldTorus B R z ι) (emb : EmbeddedTorus R z) (φ : ℝ) :
    meridional (torusMap R z) B φ = poloidalCirculation B R z φ := by
  let g := poloidalLoop R z φ
  have diff (t : ℝ) : HasDerivAt g (fderiv ℝ (torusMap R z) (t,φ) (1,0)) t :=
    HasFDerivAt.comp_hasDerivAt (f := fun x : ℝ => (x,φ)) (l := Forms.torusMap R z) t
      ((emb.contDiff_torusMap.differentiable (by norm_num)) (t,φ)).hasFDerivAt
      ((hasDerivAt_id' t).prodMk (hasDerivAt_const t φ))
  have loop : Function.Periodic g (2*π) := by
    intro t
    simp only [g,poloidalLoop,tor.per_θ_R,tor.per_θ_z]
  have per : Function.Periodic (fun t => ⟪B (g t),deriv g t⟫) (2*π) := by
    intro t
    have d := (diff (t+2*π)).comp_add_const t (2*π)
    have eq : (fun s => g (s+2*π)) = g := funext loop
    rw [eq] at d
    dsimp only
    rw [loop,(diff (t+2*π)).deriv,← d.deriv]
  have e := per.intervalIntegral_add_eq 0 (-π)
  rw [zero_add,show -π+2*π = π by ring] at e
  unfold meridional poloidalCirculation lineIntegral
  rw [← e]
  simp_rw [fun t => (diff t).deriv]
  rfl

/-- Simultaneous conclusions on the very same two tori. Both periods use
the orientation and parameter interval of the pressure sheet integrals. -/
theorem Pair.headline {P : Poly} {s o : InteriorSeed P}
    (p : Pair s o B V) (vac : VacuumField V B) :
    ∃ R z S w, s.RealizedTorus B R z ∧ o.RealizedTorus B S w ∧
      Disjoint (range (torusMap R z)) (range (torusMap S w)) ∧
      range (torusMap R z) ⊆ V ∧ range (torusMap S w) ⊆ V ∧
      closure (core R z) ⊆ core S w ∧ range (torusMap R z) ⊆ core S w ∧
      core R z ⊂ core S w ∧ closure (core S w) ⊆ V ∧
      mirrorAxis ⊆ core R z ∧ mirrorAxis ⊆ core S w ∧
      Measurement B R z s.ι ∧ Measurement B S w o.ι ∧
      ZeroPeriod (torusMap R z) B ∧ ZeroPeriod (torusMap S w) B ∧
      ∀ μ φ ψ : ℝ, 0 < μ →
        EmbeddedCurrentFreeTransform μ B {⟨R,z,s.ι,φ⟩,⟨S,w,o.ι,ψ⟩} 0 (1/3) := by
  obtain ⟨R,z,S,w,i,j,d,a,b,c,f,g,k,v,y,r,q,h⟩ := p.measurements vac
  refine ⟨R,z,S,w,i,j,d,a,b,c,f,g,k,v,y,r,q,?_,?_,h⟩
  · intro φ
    change meridional (torusMap R z) B φ = 0
    rw [period i.field i.emb φ]
    have e := (h 1 φ 0 one_pos).current_le ⟨R,z,s.ι,φ⟩ (mem_insert _ _)
    change |poloidalCirculation B R z φ / 1| ≤ 0 at e
    simpa only [div_one] using abs_nonpos_iff.mp e
  · intro ψ
    change meridional (torusMap S w) B ψ = 0
    rw [period j.field j.emb ψ]
    have e := (h 1 0 ψ one_pos).current_le ⟨S,w,o.ι,ψ⟩ (mem_insert_of_mem _ (mem_singleton _))
    change |poloidalCirculation B S w ψ / 1| ≤ 0 at e
    simpa only [div_one] using abs_nonpos_iff.mp e

end Persist.GraphMetric.AxisAudit
end PlasmaLean.Circular.Construction.Flow
