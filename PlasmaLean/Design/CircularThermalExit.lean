/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularEuclidCell
public import PlasmaLean.Design.CircularShellFunction

/-! # First exit of full Lorentz trajectories from an open region -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Liouville
open Set MeasureTheory Lorentz Fields Boundary

/-- The flow may be continued outside the cell. The observable only tests
whether the trajectory has left the open region by the given time. -/
def ThermalExit (B : Space → Space) (U : Set Space) : Prop :=
  ∀ a β : ℝ, a ≠ 0 → 0 < β →
  ∃ K : ℝ, 0 < K ∧ ∀ L : ℝ, 0 < L →
    ∃ φ : ℝ → Phase → Phase, (∀ x, φ 0 x = x) ∧
    (∀ x t, WithLp.toLp 2 (position (φ t x)) ∈ closure U →
      HasDerivAt (fun u => φ u x) (lorentz (a*L) (cartField B) (φ t x)) t) ∧
    (∀ t, Function.Bijective (φ t)) ∧
    ∀ H : ℝ, 0 ≤ H → ∀ energy : Bool,
    0 < (ensemble (weight β energy)).real (position ⁻¹' ((WithLp.toLp 2) ⁻¹' U)) ∧
    (ensemble (weight β energy)).real
      (position ⁻¹' ((WithLp.toLp 2) ⁻¹' U) ∩ {x | ∃ t ∈ Icc 0 H,
        WithLp.toLp 2 (position (φ t x)) ∉ U}) /
      (ensemble (weight β energy)).real (position ⁻¹' ((WithLp.toLp 2) ⁻¹' U)) ≤ K*(1+H)/L

theorem thermal_exit {B : Space → Space} {W U S : Set Space} {r : Space → ℝ}
    (c : Cell B U S r) (ne : U.Nonempty) (cp : IsCompact (U ∪ S))
    (hw : IsOpen W) (sub : U ∪ S ⊆ W) (hb : ContDiffOn ℝ 1 B W) :
    ThermalExit B U := by
  intro a β ha pb
  have eq : {y | 0 ≤ r y} = U ∪ S := Set.ext c.closed_side
  have op : IsOpen U := by
    rw [show U = {y | 0 < r y} from (Set.ext c.pos).symm]
    exact isOpen_lt continuous_const c.smooth.continuous
  have inc : closure U ⊆ U ∪ S := closure_minimal subset_union_left cp.isClosed
  obtain ⟨K,pK,h⟩ := euclid_fraction ha c.smooth.continuous (by rwa [eq]) hw
    (by rwa [eq]) hb (fun _ _ => c.smooth.contDiffAt)
    (fun x z => c.reg x ((c.zero x).mp z))
    (fun x z => (c.field x ((c.zero x).mp z)).1)
    (fun x z => (c.field x ((c.zero x).mp z)).2) pb op ne
    (fun x m => ((c.pos x).mpr m).le)
  refine ⟨K,pK,?_⟩
  intro L pL
  obtain ⟨φ,start,ode,bij,est⟩ := h L pL
  refine ⟨φ,start,fun x t m => ode x t ((c.closed_side _).mpr (inc m)),bij,?_⟩
  have out (x) : r x ≤ 0 ↔ x ∉ U := by rw [← c.pos,not_lt]
  simpa only [hits,out] using est

open Filter Topology

/-- A common multiplier for any finite list of regions and species. -/
def ExitBelow (B : Space → Space) (U : Set Space) (a β L T δ : ℝ) : Prop :=
  ∃ φ : ℝ → Phase → Phase, (∀ x, φ 0 x = x) ∧
    (∀ x t, WithLp.toLp 2 (position (φ t x)) ∈ closure U →
      HasDerivAt (fun u => φ u x) (lorentz (a*L) (cartField B) (φ t x)) t) ∧
    (∀ t, Function.Bijective (φ t)) ∧
    ∀ H : ℝ, 0 ≤ H → H ≤ T → ∀ energy : Bool,
    0 < (ensemble (weight β energy)).real (position ⁻¹' ((WithLp.toLp 2) ⁻¹' U)) ∧
    (ensemble (weight β energy)).real
      (position ⁻¹' ((WithLp.toLp 2) ⁻¹' U) ∩ {x | ∃ t ∈ Icc 0 H,
        WithLp.toLp 2 (position (φ t x)) ∉ U}) /
      (ensemble (weight β energy)).real (position ⁻¹' ((WithLp.toLp 2) ⁻¹' U)) < δ

theorem simultaneous_exit {ι : Type*} [Finite ι] {B : Space → Space}
    {U : ι → Set Space} {a β : ι → ℝ} {δ : ℝ} {T : ℝ → ℝ}
    (cells : ∀ i, ThermalExit B (U i)) (ha : ∀ i, a i ≠ 0) (hb : ∀ i, 0 < β i)
    (pd : 0 < δ) (slow : Tendsto (fun L => T L / L) atTop (𝓝 0)) :
    ∀ᶠ L : ℝ in atTop, ∀ i, ExitBelow B (U i) (a i) (β i) L (T L) δ := by
  rw [eventually_all]
  intro i
  obtain ⟨K,pK,flow⟩ := cells i _ _ (ha i) (hb i)
  have lim : Tendsto (fun L => K*((1:ℝ)/L + T L / L)) atTop (𝓝 0) := by
    simpa using ((tendsto_const_nhds (x := K)).mul
      ((tendsto_const_nhds.div_atTop (a := (1:ℝ)) tendsto_id).add slow))
  filter_upwards [eventually_gt_atTop (0:ℝ),lim.eventually (gt_mem_nhds pd)] with L pL e
  obtain ⟨φ,st,ode,bij,est⟩ := flow L pL
  refine ⟨φ,st,ode,bij,?_⟩
  intro H ph ht en
  refine ⟨(est H ph en).1,lt_of_le_of_lt (est H ph en).2 ?_⟩
  rw [mul_div_assoc,add_div]
  exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left
    (add_le_add le_rfl (div_le_div_of_nonneg_right ht pL.le)) pK.le) e

end PlasmaLean.Circular.Liouville
