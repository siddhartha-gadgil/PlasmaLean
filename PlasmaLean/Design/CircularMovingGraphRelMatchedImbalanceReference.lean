/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelMatchedImbalanceDivergence

/-! # Weak force balance of the unsmoothed reference stress in kinetic units -/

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
namespace Mollifier
variable {τ β : ℝ} {v : Device τ β} {r R M : ℝ}
variable {u : Traces v} {J : Gaps u} {S : Space → Space →ₗ[ℝ] Space}
open InnerProductSpace
variable {x : Space} {w L : ℝ}
open Forms
namespace Residual
variable {n X Y Z : Space} {p : ℝ}
variable {O : Set Space} {b : Surface O} {d g : Space → ℝ}
variable {A B : Space → Space} {μ : Measure Space}
variable {P : Profiles J}


def reference (v : Device τ β) (x : Space) :=
  row (v.v.pressure 32 28.8 x) (v.v.field v.H x)

theorem reference_weak (v : Device τ β) (e : Space) :
    Stress.WeakSolenoidal v.W (fun x => reference v x e) := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,inc,_,_,_,eq⟩ := v.family 1 zero_lt_one
  have t : Stress.WeakSolenoidal v.W (fun x =>
      Stress.row pulsePermeability (v.v.pressure 512696.52288 461426.870592 x) e
        (v.v.field v.H x)) := by
    intro ψ c k s
    have u : tsupport ψ ⊆ (fun x => (1:ℝ) • x) '' v.K := by
      intro x hx
      exact ⟨x,interior_subset (v.wall.wall.inside (subset_closure (s hx))),one_smul ℝ x⟩
    simpa only [inv_one,one_smul] using eq.2 e ψ c k (u.trans inc)
  have n : pulsePermeability ≠ 0 := pulsePermeability_pos.ne'
  have q (x : Space) :
      pulsePermeability * v.v.pressure 512696.52288 461426.870592 x = v.v.pressure 32 28.8 x := by
    unfold TraceVacuum.pressure
    by_cases i : x ∈ PhaseData.core v.v.R v.v.z <;>
      by_cases j : x ∈ PhaseData.core v.v.S v.v.w <;>
      norm_num [piecewise,i,j,pulsePermeability,
        Mild.Pulse.Spatial.pressureUnit,Fusion.keV]
  have a (x : Space) : reference v x e = pulsePermeability •
      Stress.row pulsePermeability (v.v.pressure 512696.52288 461426.870592 x) e
        (v.v.field v.H x) := by
    rw [reference,row,Stress.row,smul_sub,smul_smul,smul_smul,mul_add,q,
      mul_div_cancel₀ _ n,real_inner_self_eq_norm_sq]
    congr 2
    field_simp
  intro ψ c k s
  obtain ⟨i,j⟩ := t ψ c k s
  simp only [a,map_smul,smul_eq_mul]
  refine ⟨i.const_mul _,?_⟩
  rw [integral_const_mul,j,mul_zero]

end Residual

end Mollifier

end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
