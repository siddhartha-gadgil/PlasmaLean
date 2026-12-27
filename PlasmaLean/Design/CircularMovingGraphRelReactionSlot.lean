/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphRelReactionScalar

/-! # Injection of an outcome into a species slot -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel

open MeasureTheory Set PlasmaLean.Contract
open scoped NNReal

open Fields Real
open scoped RealInnerProductSpace

namespace Kernel

open Filter Topology Metric
open scoped ContDiff

namespace Local

namespace Reaction

open Flight.Species
open scoped ENNReal

/-- Extend a single momentum density by zero in the other five species. -/
def place (i : Fin 6) (f : Space → ℝ) (z : Flight.Species.Momentum) :=
  if z.1 = i then f z.2 else 0

/-- The extended function is measurable. -/
theorem place_meas {f : Space → ℝ} (h : Measurable f) (i : Fin 6) :
    Measurable (place i f) :=
  Measurable.ite (measurableSet_eq_fun measurable_fst measurable_const)
    (h.comp measurable_snd) measurable_const

/-- Integration over species does not alter a single placed density. -/
theorem place_integral (i : Fin 6) (f : Space → ℝ) :
    (∫ z, place i f z ∂Flight.Species.μ) = ∫ x, f x := by
  let g := fun j : Fin 6 => if j = i then (1 : ℝ) else 0
  have e : place i f = fun z : Flight.Species.Momentum => g z.1 * f z.2 := by
    ext z
    simp [place,g,ite_mul]
  rw [e,integral_prod_mul,integral_count]
  simp [g]

/-- Placement takes finite total mass to finite total mass. -/
theorem place_integrable {f : Space → ℝ} (h : Integrable f) (i : Fin 6) :
    Integrable (place i f) Flight.Species.μ := by
  have b : Integrable (fun j : Fin 6 => if j = i then (1 : ℝ) else 0) Measure.count := by
    simp
  unfold place
  simpa only [ite_mul,one_mul,zero_mul] using b.mul_prod h

/-- Placement preserves the L¹ norm of the difference. -/
theorem place_one (i : Fin 6) (f g : Space → ℝ) :
    (∫ z, ‖place i f z - place i g z‖ ∂Flight.Species.μ) = normOne volume (f-g) := by
  unfold normOne
  rw [← place_integral i]
  refine integral_congr_ae (ae_of_all _ fun z => ?_)
  unfold place
  by_cases e : z.1 = i <;> simp [e]

/-- Placement preserves the square of the L² norm. -/
theorem place_two (i : Fin 6) (f : Space → ℝ) :
    (∫ z, place i f z ^ 2 ∂Flight.Species.μ) = ∫ x, f x ^ 2 := by
  rw [← place_integral i]
  refine integral_congr_ae (ae_of_all _ fun z => ?_)
  unfold place
  by_cases e : z.1 = i <;> simp [e]

variable {p : ℝ≥0∞} {out : Outcome} (P : Parameters)

/-- Both function spaces use the same representative, selected by the exponent. -/
theorem Outlet.mem (o : Outlet out) (hp : p = 1 ∨ p = 2) (i : Fin 6) (u : Fiber p) :
    MemLp (place i (density P out u)) p Flight.Species.μ := by
  have h := (o.regular P u).2.2
  rcases hp with rfl | rfl
  · exact memLp_one_iff_integrable.mpr (place_integrable h.finite i)
  · apply (memLp_two_iff_integrable_sq (place_meas h.meas i).aestronglyMeasurable).mpr
    refine (place_integrable h.sq i).congr (ae_of_all _ fun z => ?_)
    unfold place
    by_cases e : z.1 = i <;> simp [e]

/-- A positive outcome as a map on the full momentum fiber. -/
def Outlet.slot (o : Outlet out) (hp : p = 1 ∨ p = 2) (i : Fin 6) (u : Fiber p) : Fiber p :=
  (o.mem P hp i u).toLp _

/-- The quotient agrees almost everywhere with its prescribed species density. -/
theorem Outlet.slot_ae (o : Outlet out) (hp : p = 1 ∨ p = 2) (i : Fin 6) (u : Fiber p) :
    ⇑(o.slot P hp i u) =ᵐ[Flight.Species.μ] place i (density P out u) :=
  MemLp.coeFn_toLp _

/-- No individual species term can be created in vacuum. -/
theorem Outlet.slot_zero (o : Outlet out) (hp : p = 1 ∨ p = 2) (i : Fin 6) :
    o.slot P hp i 0 = 0 := by
  apply Lp.ext
  filter_upwards [o.slot_ae P hp i 0,Lp.coeFn_zero ℝ p Flight.Species.μ,
    Measure.quasiMeasurePreserving_snd.ae (o.zero P (p := p))] with z a b d
  rw [a,b]
  simp [place,d]

end Reaction

end Local

end Kernel

end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel
