/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelColumnWedgePacketCompare

/-! # Mixed active and inactive weights for the dyadic cone law -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Column.Change
open Fields MeasureTheory Set Filter Topology Real Metric
open scoped ENNReal ContDiff

open Planar Flight Flight.Species Rel.Kernel Kernel.Local.Reaction
open scoped NNReal RealInnerProductSpace Convolution

namespace Wedge.Packet
open Remove

variable {T e M P D Z L : ℝ} {d : Calibrated} {par : Parameters}
    {angle : Fin 6 → ℝ → ℝ} {H : ℝ → Space} {l r₀ : Seed (charges e)}
    {r : Realization T e M P D Z L d par angle H l r₀}
    {R C ε h : ℝ} {α : Fin 6 → ℝ} {m : Fin 6 → Domain → ℝ}

/-- Inactive means zero angular rate, irrespective of charge. The outer
comparison uses a constant weight on precisely these slots. -/
structure Family (r : Realization T e M P D Z L d par angle H l r₀)
    (α : Fin 6 → ℝ) (R : ℝ) where
  setup : ∀ i, 0 < α i → Setup r i (α i) R

namespace Family

theorem exists_family (r : Realization T e M P D Z L d par angle H l r₀)
    (R : ℝ) (law : ∀ i s, 0 < s → angle i s = α i / s^3) :
    Nonempty (Family r α R) :=
  ⟨⟨fun i p => Classical.choice (Wedge.make r i p (law i) R)⟩⟩

variable (v : Family r α R)

def test (n : ℕ) (h : ℝ) (i : Fin 6) : Domain → ℝ :=
  if p : 0 < α i then lift (v.setup i p) (Cone.cutoff n) h else fun _ => 1

theorem active (n : ℕ) (h : ℝ) {i : Fin 6} (p : 0 < α i) :
    v.test n h i = lift (v.setup i p) (Cone.cutoff n) h := by simp [test,p]

theorem inactive (n : ℕ) (h : ℝ) {i : Fin 6} (p : ¬0 < α i) :
    v.test n h i = fun _ => 1 := by simp [test,p]

theorem sandwich (n : ℕ) (a : 0 ≤ h) (b : h ≤ 1) (i : Fin 6) (z : Domain) :
    3/4*Multiplier.collisionWeights α n i ‖z.2.2‖ ≤ v.test n h i z ∧
    v.test n h i z ≤ 5/4*Multiplier.collisionWeights α n i ‖z.2.2‖ := by
  by_cases p : 0 < α i
  · rw [v.active n h p]
    simp only [Multiplier.collisionWeights,p,ite_true]
    exact (v.setup i p).sandwich (Cone.cutoff n) a b (z.1,z.2.1 2) z.2.2
  · rw [v.inactive n h p]
    norm_num [Multiplier.collisionWeights,p]

theorem price (n : ℕ) (a : 0 ≤ h) (b : h ≤ 1) :
    Price α (Cone.cutoff n) (v.test n h) := by
  intro i p z
  rw [v.active n h p]
  exact ((v.setup i p).sandwich _ a b (z.1,z.2.1 2) z.2.2).1

theorem lift_measurable {i : Fin 6} (s : Setup r i (α i) R) (ε h : ℝ) :
    Measurable (lift s ε h) := by
  have e : Measurable (fun z : Domain => blur (star r i) h (flat z).1) :=
    ((blur_lipschitz s.lip h).continuous.comp flat.continuous.fst).measurable
  have u : Measurable (fun z : Domain => w ε ‖z.2.2‖) :=
    (measurable_const.add (proj.continuous.norm.measurable.pow_const 2)).inv
  have c := s.cut.regular.continuous.measurable.comp proj.continuous.norm.measurable
  have g := (continuous_fst.inner (𝕜 := ℝ) continuous_snd).measurable.comp
    (proj.continuous.measurable.prodMk e)
  exact u.mul (measurable_const.add ((c.mul u).mul g))

theorem meas (n : ℕ) (h : ℝ) (i : Fin 6) : Measurable (v.test n h i) := by
  by_cases p : 0 < α i
  · rw [v.active n h p]
    exact lift_measurable _ _ _
  · rw [v.inactive n h p]
    exact measurable_const

theorem weight (n : ℕ) (a : 0 ≤ h) (b : h ≤ 1) : Weight (v.test n h) := by
  refine ⟨v.meas n h,?_,?_⟩
  · intro i z
    by_cases p : 0 < α i
    · exact (mul_nonneg (by norm_num : (0:ℝ) ≤ 3/4) (Compensated.wp _ _)).trans
        (v.price n a b i p z)
    · rw [v.inactive n h p]
      exact zero_le_one
  · intro i z u
    have l := inv_pos z.2.2
    by_cases p : 0 < α i
    · have y : w (Cone.cutoff n) ‖z.2.2‖ ≤ invSquare z.2.2 := by
        rw [invSquare,one_div,w,Compensated.w]
        simpa only [one_div] using one_div_le_one_div_of_le
          (sq_pos_of_pos (norm_pos_iff.mpr u))
          (le_add_of_nonneg_left (sq_nonneg (Cone.cutoff n)))
      rw [v.active n h p]
      exact ((v.setup i p).sandwich (Cone.cutoff n) a b (z.1,z.2.1 2) z.2.2).2.trans
        (by linarith)
    · rw [v.inactive n h p]
      linarith

end Family

end Wedge.Packet
end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Column.Change
