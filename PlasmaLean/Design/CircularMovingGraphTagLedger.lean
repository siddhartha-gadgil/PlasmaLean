/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphTagMeasure
import Mathlib.MeasureTheory.Integral.Bochner.Set

/-! # Adding the binary correction to the flight and collision estimates -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Bath
open MeasureTheory Set

variable {X : Type*} [MeasurableSpace X] {μ : Measure X} {f g m : X → ℝ}

/-- One step of T4. The hypotheses separate unlabelled flight accounting,
transport of the post-reset excess to the two destinations, and the velocity
kernel's entropy drop. The field energy occurs just once. -/
theorem TagData.step (h : TagData μ f g m) {A : Set X} (ma : MeasurableSet A)
    {field remaining wall ref outer pre post action : ℝ}
    (flight : remaining + wall ≤ (∫ x, entropy (f x) (m x) ∂μ) + field + ref)
    (transport : pre - remaining + tagBase * outer =
      (∫ x, tagEntropy (f x) (Aᶜ.indicator g x) (m x) ∂μ) -
      (∫ x, entropy (f x) (m x) ∂μ))
    (collision : post + action ≤ pre) :
    post + action + (wall + tagBase * outer) ≤
      (∫ x, tagEntropy (f x) (g x) (m x) ∂μ) + field + ref +
      tagRate * ∫ x in A, g x ∂μ := by
  linarith only [flight, transport, collision, (abs_le.mp (h.reset ma)).2]

/-- Accumulation of the tagged entropy inequality, simultaneously for every
prefix of the mesh. Here action already includes the step length. -/
theorem tag_ledger (E action wall outer ref first : ℕ → ℝ)
    (step : ∀ i, E (i+1) + action i + (wall i + tagBase * outer i) ≤
      E i + ref i + tagRate * first i) (n : ℕ) :
    E n + (∑ i ∈ Finset.range n, action i) +
      ((∑ i ∈ Finset.range n, wall i) + tagBase * ∑ i ∈ Finset.range n, outer i) ≤
    E 0 + (∑ i ∈ Finset.range n, ref i) + tagRate * ∑ i ∈ Finset.range n, first i := by
  induction n with
  | zero => simp
  | succ n ih =>
    simp only [Finset.sum_range_succ]
    linarith only [step n, ih]

/-- Cancellation of the initial order-one binary cost with the terminal and
wall costs. The two remaining charges to first exits come from the reset and
the terminal deficit. Only an upper bound on the inventory change is used. -/
theorem tag_cancel {initial final mass outer first inventory bound
    wall ref action a : ℝ}
    (ledger : final + action + (wall + tagBase * outer) ≤
      tagBase * initial + ref + tagRate * first)
    (terminal : tagBase * mass - tagRate * (inventory + first) ≤ final)
    (conservation : mass + outer = initial)
    (strip : inventory ≤ bound)
    (dualWall : -a * outer + (1 - Real.exp (-a)) * ref ≤ wall) :
    action ≤ a * outer + Real.exp (-a) * ref + 2 * tagRate * first + tagRate * bound := by
  rw [← conservation] at ledger
  linarith only [ledger,terminal,dualWall,mul_le_mul_of_nonneg_left strip tagRate_nonneg]

/-- The two-destination split of binary excess in flight coordinates.
A is the first-hit set for the internal boundary and D the set exiting the
vessel. At an outer exit no label remains. The flux Jacobian is separate. -/
theorem TagData.destinations (h : TagData μ f g m) {A D : Set X}
    (ma : MeasurableSet A) (md : MeasurableSet D)
    (lost : ∀ x ∈ D, Aᶜ.indicator g x = 0) :
    (∫ x in Dᶜ, f x * binaryCost (tagP (f x) (Aᶜ.indicator g x)) ∂μ) +
      tagBase * (∫ x in D, f x ∂μ) =
      (∫ x, tagEntropy (f x) (Aᶜ.indicator g x) (m x) ∂μ) -
      (∫ x, entropy (f x) (m x) ∂μ) := by
  have r := h.discard ma
  let w := fun x => tagEntropy (f x) (Aᶜ.indicator g x) (m x) - entropy (f x) (m x)
  have iw : Integrable w μ := r.integrable.sub h.cost
  rw [← integral_sub r.integrable h.cost]
  change _ = ∫ x, w x ∂μ
  rw [← integral_add_compl md iw,add_comm,← integral_const_mul]
  congr 1
  swap
  · apply integral_congr_ae
    apply ae_of_all
    intro x
    simp [w,tag_formula (r.nonneg x) (r.le x) (r.pos x)]
  · apply setIntegral_congr_fun md
    intro x hx
    simp [w,lost x hx,tag_zero ((h.nonneg x).trans (h.le x)) (h.pos x)]

end PlasmaLean.Circular.Construction.Flow.Persist.Bath
