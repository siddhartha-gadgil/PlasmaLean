/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularStressWeak
public import PlasmaLean.Design.CircularStressJump

/-! # Distributional magnetic and force balance for a vacuum interface -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow
open Set Filter Topology Fields MeasureTheory Real
open scoped Interval
open PolynomialField Vacuum Design.RationalStellarator Real Rotation
open Harmonic Axis Control Forms Contract CircleEquation
open PlasmaLean.Circular.CoilControl.Newton

namespace Stress

open PhaseData

open scoped Classical

def Equilibrium (U : Set Space) (μ : ℝ) (p : Space → ℝ) (B : Space → Space) :=
  WeakSolenoidal U B ∧ ∀ v : Space, WeakSolenoidal U (fun x => row μ (p x) v (B x))

theorem balance {R z : ℝ → ℝ → ℝ} (emb : EmbeddedTorus R z)
    (op : IsOpen (core R z)) (compact : IsCompact (closure (core R z)))
    {U V : Set Space} {F G : Space → Space} (vf : VacuumField U F) (vg : VacuumField V G)
    (cu : closure (core R z) ⊆ U) (su : range (torusMap R z) ⊆ U)
    (sv : range (torusMap R z) ⊆ V)
    (tf : ∀ y, ∃ v, fderiv ℝ (torusMap R z) y v = F (torusMap R z y))
    (tg : ∀ y, ∃ v, fderiv ℝ (torusMap R z) y v = G (torusMap R z y))
    {μ p q : ℝ} (pm : 0 < μ)
    (jump : ∀ y, ‖G (torusMap R z y)‖^2 = ‖F (torusMap R z y)‖^2 + 2*μ*(p-q)) :
    Equilibrium (core R z ∪ V) μ ((core R z).piecewise (fun _ => p) (fun _ => q))
      ((core R z).piecewise F G) := by
  have a := vf.contDiffOn.of_le (show (1:WithTop ℕ∞) ≤ 2 by norm_num)
  have b := vg.contDiffOn.of_le (show (1:WithTop ℕ∞) ≤ 2 by norm_num)
  constructor
  · refine weak_jump emb op compact vf.isOpen vg.isOpen cu su sv a b
      vf.div_eq_zero vg.div_eq_zero ?_
    intro y
    obtain ⟨s,hs⟩ := tf y
    obtain ⟨t,ht⟩ := tg y
    exact ⟨s-t,by rw [map_sub,hs,ht]⟩
  · intro v
    have eq : (fun x => row μ ((core R z).piecewise (fun _ => p) (fun _ => q) x) v
        ((core R z).piecewise F G x)) =
        (core R z).piecewise (row μ p v ∘ F) (row μ q v ∘ G) := by
      funext x
      by_cases hx : x ∈ core R z <;> simp [hx,piecewise]
    rw [eq]
    exact weak_jump emb op compact vf.isOpen vg.isOpen cu su sv
      ((row_smooth μ p v).comp_contDiffOn a) ((row_smooth μ q v).comp_contDiffOn b)
      (fun _ hx => row_div vf hx μ p v) (fun _ hx => row_div vg hx μ q v)
      (fun y => row_jump pm (jump y) (tf y) (tg y) v)

end Stress

end PlasmaLean.Circular.Construction.Flow
