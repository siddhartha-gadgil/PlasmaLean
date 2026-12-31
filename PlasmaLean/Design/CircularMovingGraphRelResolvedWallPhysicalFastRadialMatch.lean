/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedWallPhysicalFastRadialBand
public import PlasmaLean.Design.CircularMovingGraphRelResolvedWallPhysicalFastNear

/-! # Matching exact cells to the full source operator -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
open Fields MeasureTheory Set Filter Topology Metric
open Bath.Burn Bath.Burn.Rel
open scoped NNReal ENNReal ContDiff RealInnerProductSpace

open Layer
namespace Matched

open Flight Flight.Species Kernel
open Rel.Mild Rel.Mild.Pulse RelJump
open scoped Classical
namespace Resolved.WallPhysical.Fast
open Bath (Turn turn angularFactor angularStep turnLinear)
open Resolved.Angular


variable {q : Fin 6 → ℝ} {T ρ M N P L K t : ℝ} {G : ℝ → Cell → Cell}
    {χ : Weight} {E : Set Space}

/-- An exact treatment of space as a parameter requires no measurability
of the choice of a cell when both global functions are already measurable. -/
def Matches (G : ℝ → Cell → Cell) (t ρ : ℝ) (f g : Phase → ℝ) :=
  ∀ z, ∃ v : Cell, ⇑v =ᵐ[Species.μ] (fun y => f (z,y)) ∧
    ∀ᵐ y ∂Species.μ, G t v y - ρ*v y = g (z,y)

theorem Matches.realize {f g : Phase → ℝ} (h : Matches G t ρ f g)
    (a : Source q T ρ M N P G) {u : Total} (e : ⇑u =ᵐ[ν] f)
    (j : Measurable g) : collision a t u =ᵐ[ν] g := by
  refine (collision_ae a t u).trans ?_
  have m : Measurable (⇑(a.spatial t u) - ρ • ⇑u) :=
    (Lp.stronglyMeasurable _).measurable.sub
      ((Lp.stronglyMeasurable _).measurable.const_smul _)
  apply (Measure.ae_prod_iff_ae_ae (measurableSet_eq_fun m j)).mpr
  filter_upwards [Measure.ae_ae_of_ae_prod e,RelFiber.curry_ae ENNReal.one_ne_top u,
    RelFiber.lift_ae ENNReal.one_ne_top a.joint a.lip a.zero t u] with z c d k
  obtain ⟨v,w,b⟩ := h z
  have eq : atPoint u z = v := Lp.ext ((d.trans c).trans w.symm)
  change ⇑(G t (atPoint u z)) =ᵐ[Species.μ] _ at k
  rw [eq] at k
  filter_upwards [c,w,k,b] with y i l x r
  change G t v y = a.spatial t u (z,y) at x
  exact show a.spatial t u (z,y) - ρ*u (z,y) = _ from by
    rw [← x,i,← l,r]

theorem RadialTrial.crop (h : RadialTrial χ) (m : MeasurableSet E)
    (t : ℝ) : ∃ v : Total,
      ⇑v =ᵐ[ν] (onException E)ᶜ.indicator (eval χ t) ∧
      MemLp (⇑v) 2 ν ∧
      (Truncated L (h.test.density t) → Truncated L v) ∧
      ⇑(h.test.density t) - ⇑v =ᵐ[ν] (onException E).indicator (eval χ t) := by
  have b : MeasurableSet (onException E) := measurable_fst m
  have z := (h.test.density_ae t)
  have c : MemLp (eval χ t) 1 ν := (Lp.memLp (h.test.density t)).ae_eq z
  have e := c.indicator b.compl.nullMeasurableSet
  refine ⟨e.toLp _,e.coeFn_toLp,((eval_mem h.test t).indicator b.compl.nullMeasurableSet).ae_eq
    e.coeFn_toLp.symm,?_,?_⟩
  · intro p
    filter_upwards [z,e.coeFn_toLp,p] with y i j k l
    rw [j]
    by_cases q : y ∈ (onException E)ᶜ
    · rw [indicator_of_mem q,← i,k l]
    exact indicator_of_notMem q _
  filter_upwards [z,e.coeFn_toLp] with y i j
  rw [Pi.sub_apply,i,j]
  by_cases v : y ∈ onException E <;> simp [v]

end Resolved.WallPhysical.Fast
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
