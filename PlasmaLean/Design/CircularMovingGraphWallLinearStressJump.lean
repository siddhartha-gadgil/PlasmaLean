/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphWallLinearStressLift

/-! # The two geometric pressure jumps as continuous dual loads -/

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

namespace Stress
open Audit

variable {i o : CurvedFace} {Ψ : Space ≃ₜ Space}
    {U V D K W : Set Space} {l μ p q b C : ℝ} {j : Jet K 0}
    {A B G F : Map3} {H : Space → Space}
    {v : TraceVacuum l j A B G F}
    (u : WallData v H μ p q b i o U V D W Ψ C)

variable {ρ σ γ : ℝ}
    (s : ShiftCompletion (mass i o Ψ v ρ σ) (action u γ) 1)

/-- A continuous geometric multiplier on the angular cell is bounded. -/
theorem bounded {J : Label} (c : Continuous J) : MemLp J ⊤ cellMeasure := by
  let K := Icc (0:ℝ) (2*π)
  have t : IsCompact (K ×ˢ K) := isCompact_Icc.prod isCompact_Icc
  obtain ⟨M,h⟩ := t.exists_bound_of_continuousOn c.continuousOn
  apply memLp_top_of_bound c.aestronglyMeasurable M
  rw [cellMeasure,Measure.prod_restrict]
  filter_upwards [ae_restrict_mem (measurableSet_Ioc.prod measurableSet_Ioc)] with y hy
  exact h y ⟨Ioc_subset_Icc_self hy.1,Ioc_subset_Icc_self hy.2⟩

/-- Pairing the equilibrium multiplier times the measured height with a test
height yields precisely the surface work on the angular chart. -/
theorem sheet_load {J : Label} (c : Continuous J) (f : Audit.Surface) :
    ∃ L : Audit.Surface →L[ℝ] ℝ, ∀ h : Label, ∀ r : Continuous h,
      L (Audit.surface r) = sheet J f h := by
  have a : MemLp (fun z => J z * f z) 2 cellMeasure := (bounded c).fun_mul (Lp.memLp f)
  refine ⟨innerSL ℝ (a.toLp _),fun h r => ?_⟩
  change ⟪a.toLp _,Audit.surface r⟫ = _
  rw [L2.inner_def,sheet]
  apply integral_congr_ae
  filter_upwards [a.coeFn_toLp,(surface_mem r).coeFn_toLp] with z u v
  rw [Audit.surface,u,v,Real.inner_apply]
  ring

variable (r : Normal u s) (e : Strain u s) (k : Audit.Labels u s)
  (x : s.V) (w : Dilation.KineticSpace v)

/-- Both jumps act in the same dual space as the pressures. -/
theorem jumps (pm : 0 < μ) (pp : 0 < p) (pq : 0 < q) (pg : 0 < γ)
    (hr : 0 < ρ) (hs : 0 < σ) :
    ∃ L M : Heights →L[ℝ] ℝ, ∀ a : Motion i o Ψ,
      L (r.h (s.i a)) = (Audit.residual u s e k x w).first (first a) ∧
      M (r.g (s.i a)) = (Audit.residual u s e k x w).last (last a) := by
  obtain ⟨A,hA⟩ := sheet_load (jump_reg u).1 (k.f x)
  obtain ⟨B,hB⟩ := sheet_load (jump_reg u).2 (k.g x)
  obtain ⟨L,t⟩ := inner_face u s r k pm pp pq pg hr hs (μ⁻¹ • (A.comp k.f))
    (fun y hy => by simp [hy])
  obtain ⟨M,v⟩ := outer_face u s r k pm pp pq pg hr hs (μ⁻¹ • (B.comp k.g))
    (fun y hy => by simp [hy])
  refine ⟨L,M,fun a => ?_⟩
  rw [t,v]
  change μ⁻¹ * A (k.f (s.i a)) = _ ∧ μ⁻¹ * B (k.g (s.i a)) = _
  rw [k.inner,k.outer,hA,hB]
  exact ⟨rfl,rfl⟩

end Stress
end WallLinear
end Persist.GraphMetric
end PlasmaLean.Circular.Construction.Flow
