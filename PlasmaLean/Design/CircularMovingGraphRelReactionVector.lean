/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphRelReactionComponent

/-! # The six-species reaction on momentum fibers -/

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

variable {p : ℝ≥0∞} (P : Parameters)

/-- The signed pointwise D–T reaction vector. The two helium components are
ordered slow then fast, and the last component carries the neutral product. -/
def net (u : Fiber p) (z : Flight.Species.Momentum) :=
  place 4 (density P alpha u) z + place 5 (density P neutron u) z -
    (place 0 (density P takeD u) z + place 1 (density P takeT u) z)

/-- Place both births and both removals in the exact same momentum fiber. -/
def raw (hp : p = 1 ∨ p = 2) (u : Fiber p) : Fiber p :=
  outlet_alpha.slot P hp 4 u + outlet_neutron.slot P hp 5 u -
    (outlet_D.slot P hp 0 u + outlet_T.slot P hp 1 u)

/-- The fiber class agrees with the signed event handler. -/
theorem raw_ae (hp : p = 1 ∨ p = 2) (u : Fiber p) :
    ⇑(raw P hp u) =ᵐ[Flight.Species.μ] net P u := by
  unfold raw
  filter_upwards [Lp.coeFn_sub
    (outlet_alpha.slot P hp 4 u + outlet_neutron.slot P hp 5 u)
    (outlet_D.slot P hp 0 u + outlet_T.slot P hp 1 u),
    Lp.coeFn_add (outlet_alpha.slot P hp 4 u) (outlet_neutron.slot P hp 5 u),
    Lp.coeFn_add (outlet_D.slot P hp 0 u) (outlet_T.slot P hp 1 u),
    outlet_D.slot_ae P hp 0 u,outlet_T.slot_ae P hp 1 u,
    outlet_alpha.slot_ae P hp 4 u,outlet_neutron.slot_ae P hp 5 u]
    with z a b c d e f g
  rw [a,Pi.sub_apply,b,c,Pi.add_apply,Pi.add_apply,d,e,f,g]
  rfl

/-- A reaction creates no particles in vacuum. -/
theorem raw_zero (hp : p = 1 ∨ p = 2) : raw P hp 0 = 0 := by
  rw [raw,outlet_alpha.slot_zero,outlet_neutron.slot_zero,outlet_D.slot_zero,
    outlet_T.slot_zero,add_zero,sub_self]

/-- Each species has the required sign and the two inactive slots vanish. -/
theorem net_slots (u : Fiber p) (x : Space) :
    net P u (0,x) = -density P takeD u x ∧
    net P u (1,x) = -density P takeT u x ∧
    net P u (2,x) = 0 ∧ net P u (3,x) = 0 ∧
    net P u (4,x) = density P alpha u x ∧
    net P u (5,x) = density P neutron u x := by
  norm_num [net,place,Fin.ext_iff]

/-- Reaction count of a fiber, before multiplication by the common activation. -/
def events (u : Fiber p) :=
  count cap cap (scaledRate P.c P.q) (feed P u 0) (feed P u 1)

/-- Exact local particle balances, including the charged count decrease
and the complementary neutron. -/
theorem net_counts (u : Fiber p) :
    (∫ x, net P u (0,x)) = -events P u ∧
    (∫ x, net P u (1,x)) = -events P u ∧
    (∫ x, net P u (2,x)) = 0 ∧ (∫ x, net P u (3,x)) = 0 ∧
    (∫ x, net P u (4,x)) = events P u ∧
    (∫ x, net P u (5,x)) = events P u := by
  simp only [fun x => (net_slots P u x).1,fun x => (net_slots P u x).2.1,
    fun x => (net_slots P u x).2.2.1,fun x => (net_slots P u x).2.2.2.1,
    fun x => (net_slots P u x).2.2.2.2.1,fun x => (net_slots P u x).2.2.2.2.2,
    events,integral_zero,integral_neg,outlet_D.integral,outlet_T.integral,
    outlet_alpha.integral,outlet_neutron.integral,and_self]

variable [Fact (1 ≤ p)]

/-- Lipschitz action in the actual direct sum of momentum spaces. -/
theorem raw_lip (hp : p = 1 ∨ p = 2) :
    ∃ K : ℝ≥0, LipschitzWith K (raw P hp) := by
  obtain ⟨_,d⟩ := outlet_D.slot_lip P hp 0
  obtain ⟨_,t⟩ := outlet_T.slot_lip P hp 1
  obtain ⟨_,a⟩ := outlet_alpha.slot_lip P hp 4
  obtain ⟨_,n⟩ := outlet_neutron.slot_lip P hp 5
  exact ⟨_,(a.add n).sub (d.add t)⟩

/-- The reaction is also bounded in the fiber norm. This is needed when
the common activation itself depends on the evolving populations. -/
theorem raw_bound (hp : p = 1 ∨ p = 2) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ u, ‖raw P hp u‖ ≤ B := by
  obtain ⟨D,x,d⟩ := outlet_D.slot_bound P hp 0
  obtain ⟨T,y,t⟩ := outlet_T.slot_bound P hp 1
  obtain ⟨A,v,a⟩ := outlet_alpha.slot_bound P hp 4
  obtain ⟨N,w,n⟩ := outlet_neutron.slot_bound P hp 5
  refine ⟨A+N+(D+T),by positivity,fun u => ?_⟩
  exact (norm_sub_le _ _).trans (add_le_add
    ((norm_add_le _ _).trans (add_le_add (a u) (n u)))
    ((norm_add_le _ _).trans (add_le_add (d u) (t u))))

end Reaction

end Local

end Kernel

end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel
