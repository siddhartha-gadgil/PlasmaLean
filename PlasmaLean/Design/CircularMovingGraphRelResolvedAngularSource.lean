/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedAngularFiber

/-! # The local reaction law induces a global L² Lipschitz bound -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
open Fields MeasureTheory Set Filter Topology Metric
open Bath.Burn Bath.Burn.Rel
open scoped NNReal ENNReal ContDiff RealInnerProductSpace

open Layer
namespace Matched

open Flight Flight.Species Kernel
open Rel.Mild Rel.Mild.Pulse
open RelJump
open scoped Classical
namespace Resolved.Angular

open Bath (Turn turn angularFactor angularStep turnLinear)

open Discrepancy.Comparison
variable {q m : Fin 6 → ℝ} {T ρ M N P R δ : ℝ} {G : ℝ → Cell → Cell}
    {a : Source q T ρ M N P G} {ν₀ : Fin 6 → ℝ → ℝ} {h : ∀ i, Measurable (ν₀ i)}
    {pm : ∀ i, 0 < m i} {κ : MaxwellGroup.Kernel} {p : 0 ≤ T} {D H : Flight.Field}
    {x₀ : Total} {u₀ : MaxwellGroup.State} {u : MaxwellGroup.History T} {f : ℝ → Total}
    {φ χ : Weight}

open Discrepancy.Exterior
variable {L : ℝ} {x y : Total}


def collision (a : Source q T ρ M N P G) (t : ℝ) (x : Total) : Phase → ℝ :=
  ⇑(a.spatial t x - ρ • x)

theorem collision_ae (a : Source q T ρ M N P G) (t : ℝ) (x : Total) :
    collision a t x =ᵐ[ν] ⇑(a.spatial t x) - ρ • ⇑x :=
  (Lp.coeFn_sub ..).trans (EventuallyEq.rfl.sub (Lp.coeFn_smul ..))

theorem source_lipschitz (b : Lift L G) :
    ∃ K ≥ (0:ℝ), ∀ a : Source q T ρ M N P G, ∀ t : ℝ, ∀ x y : Total,
      MemLp (⇑x) 2 ν → MemLp (⇑y) 2 ν → Truncated L x → Truncated L y →
      Bound (⇑(a.spatial t x) - ⇑(a.spatial t y)) (K * size (⇑x - ⇑y)) := by
  obtain ⟨K,p,h⟩ := b.estimate
  refine ⟨Real.sqrt K,Real.sqrt_nonneg _,?_⟩
  intro a t x y mx my hx hy
  refine fibers_bound (Real.sqrt_nonneg K) (mx.sub my)
    ((Lp.aestronglyMeasurable _).sub (Lp.aestronglyMeasurable _)) ?_
  filter_upwards [fibers mx hx,fibers my hy,RelFiber.curry_ae ENNReal.one_ne_top x,
    RelFiber.curry_ae ENNReal.one_ne_top y,
    RelFiber.lift_ae ENNReal.one_ne_top a.joint a.lip a.zero t x,
    RelFiber.lift_ae ENNReal.one_ne_top a.joint a.lip a.zero t y] with z bx by' fx fy gx gy
  obtain ⟨i,e⟩ := h t bx.1 by'.1 bx.2 by'.2
  have v : (fun w => (G t (atPoint x z) w - G t (atPoint y z) w)^2) =ᵐ[Species.μ]
      fun w => (⇑(a.spatial t x) - ⇑(a.spatial t y)) (z,w)^2 :=
    (gx.sub gy).mono fun _ eq => congrArg (· ^ 2) eq
  refine ⟨i.congr v,?_⟩
  rw [← integral_congr_ae v,Real.sq_sqrt p]
  exact e.trans_eq (congrArg (K*·) (integral_congr_ae
    ((fx.sub fy).mono fun _ eq => congrArg (· ^ 2) eq)))

def Cost (G : ℝ → Cell → Cell) (q : Fin 6 → ℝ) (T ρ M N P L K : ℝ) :=
  ∀ a : Source q T ρ M N P G, ∀ t : ℝ, ∀ x y : Total,
    MemLp (⇑x) 2 ν → MemLp (⇑y) 2 ν → Truncated L x → Truncated L y →
    Bound (collision a t x - collision a t y) (K * size (⇑x - ⇑y))

theorem cost (b : Lift L G) : ∃ K ≥ (0:ℝ), Cost G q T ρ M N P L K := by
  obtain ⟨K,p,h⟩ := source_lipschitz (q:=q) (T:=T) (ρ:=ρ) (M:=M) (N:=N) (P:=P) b
  refine ⟨K+|ρ|,by positivity,?_⟩
  intro a t x y mx my hx hy
  rw [add_mul]
  refine ((h a t x y mx my hx hy).sub ((self_bound (mx.sub my)).smul ρ)).congr ?_
  rw [smul_sub,sub_sub_sub_comm]
  exact ((collision_ae a t x).sub (collision_ae a t y)).symm

end Resolved.Angular

end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
