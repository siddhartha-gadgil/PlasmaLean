/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialWallCausal

/-! # An insulated wall with arbitrary passive thermal couplings -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
open Set Filter Topology
open Burn.Operating (Plant)
open scoped NNReal


/-- A finite network of ideal wall patches. Heat capacity is in J/K, area
in square metres and thermal conductance in W/K. Each link is passive and
reciprocal. The network has no links to any external reservoir. -/
structure WallNetwork (ι : Type) where
  capacity : ι → ℝ
  area : ι → ℝ
  link : ι → ι → ℝ
  heat : ∀ i, 0 < capacity i
  size : ∀ i, 0 < area i
  passive : ∀ i j, 0 ≤ link i j
  symmetric : ∀ i j, link i j = link j i

namespace WallNetwork
variable {ι : Type} [Fintype ι] (n : WallNetwork ι)

/-- Net conductive heat flow in watts into patch i. -/
def exchange (X : ι → ℝ) (i : ι) := ∑ j, n.link i j * (X j - X i)

/-- No conductive power crosses the outside of the network. -/
theorem conservative (X : ι → ℝ) : ∑ i, n.exchange X i = 0 := by
  have e : (∑ i, n.exchange X i) = ∑ i, -n.exchange X i := by
    simp only [exchange,← Finset.sum_neg_distrib]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl fun j _ => ?_)
    rw [n.symmetric j i]
    ring
  rw [Finset.sum_neg_distrib] at e
  linarith

/-- Conduction dissipates the squared deviations from any constant
reference temperature, whether or not the network is connected. -/
theorem dissipative (X : ι → ℝ) (b : ℝ) :
    (∑ i, (X i - b)*n.exchange X i) ≤ 0 := by
  let F (i j : ι) := (X i - b)*(n.link i j * (X j - X i))
  have q : (∑ i, ∑ j, F i j) ≤ ∑ i, ∑ j, -F j i := by
    refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
    unfold F
    rw [n.symmetric j i]
    nlinarith only [mul_nonneg (n.passive i j) (sq_nonneg (X j - X i))]
  have z : (∑ i, ∑ j, -F j i) = -(∑ i, ∑ j, F i j) := by
    simp only [Finset.sum_neg_distrib]
    rw [Finset.sum_comm]
  rw [z] at q
  simp only [exchange,Finset.mul_sum]
  change (∑ i, ∑ j, F i j) ≤ 0
  linarith only [q]

/-- The only external heat input is incident flux q in W/m², integrated
over the patch. There is no electrical or residual volumetric heating. -/
structure Dynamics (q T : ι → ℝ → ℝ) : Prop where
  initial : ∀ i, T i 0 = 300
  law : ∀ i t, t ∈ Icc (0:ℝ) 10 → HasDerivAt (T i)
    ((n.area i*q i t + n.exchange (fun j => T j t) i)/n.capacity i) t

/-- Uniform equilibrium solves the equations whenever the incident flux
vanishes during the test, even if the later load is unrestricted. -/
theorem equilibrium {q : ι → ℝ → ℝ} (h : ∀ i t, t ∈ Icc (0:ℝ) 10 → q i t = 0) :
    n.Dynamics q (fun _ _ => 300) := by
  refine ⟨fun _ => rfl,fun i t ht => ?_⟩
  simpa [h i t ht,exchange] using hasDerivAt_const t (300:ℝ)

end WallNetwork

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
