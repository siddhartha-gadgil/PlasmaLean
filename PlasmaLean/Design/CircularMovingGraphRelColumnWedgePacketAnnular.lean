/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelColumnWedgePacketCone

/-! # Admissible independent annular probes on the active and inactive slots -/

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

namespace Family

variable (v : Family r α R) {K : Set Space} {ψ : ℝ × Space → ℝ} {B : ℝ}

theorem smooth (n : ℕ) (p : 0 < h) (i : Fin 6) (z : Domain) (q : z.2.2 ≠ 0) :
    ContDiffAt ℝ ∞ (v.test n h i) z := by
  by_cases y : 0 < α i
  · rw [v.active n h y]
    exact Remove.lift_smooth _ _ p z q
  · rw [v.inactive n h y]
    exact contDiffAt_const

theorem data {m g j φ : Domain → ℝ} {i : Fin 6} (n : ℕ)
    (w : Coefficients T K R m g j) (o : Outer φ)
    (p : 0 < h) (q : h ≤ Cone.cutoff n) (k : IsCompact K) :
    Data T K (planar r i) (diffusive (angle i)) m g j (φ * v.test n h i) := by
  by_cases y : 0 < α i
  · rw [v.active n h y]
    exact w.weighted_data _ o (Cone.cutoff_pos _) (Cone.cutoff_le _) p q k
  · rw [v.inactive n h y,show (fun _ : Domain => (1:ℝ)) = 1 from rfl,mul_one]
    exact w.any_data r i o k

def tests (n : ℕ) (B h ρ : ℝ) (ψ : ℝ × Space → ℝ) : Pulse.Weight :=
  fun i => Remove.mask ρ (Remove.outer B ψ * v.test n h i)

theorem annular (n : ℕ) (p : 0 < h) (q : h ≤ Cone.cutoff n)
    {ρ : ℝ} (u : 0 < B) (y : 0 < ρ) (c : ContDiff ℝ ∞ ψ)
    (k : HasCompactSupport ψ) (nψ : ∀ x, 0 ≤ ψ x) :
    Remove.Annular (ψ := ψ) B ρ (v.tests n B h ρ ψ) := by
  have o := Remove.outer_test u c k
  have e := Remove.pulse_test (φ := fun i => Remove.outer B ψ * v.test n h i) y
    (fun _ => o.compact.mul_right)
    (fun i z a => o.smooth.contDiffAt.mul (v.smooth n p i z a))
  refine ⟨e.1,e.2,?_,?_⟩
  · intro i z
    exact mul_nonneg (Remove.range ρ z.2.2).1 (mul_nonneg (Remove.outer_nonneg B (nψ _))
      ((v.weight n p.le (q.trans (Cone.cutoff_le n))).nonneg i z))
  · intro i z a
    have j : χ ρ z.2.2 ≠ 0 := left_ne_zero_of_mul a
    have m : Remove.outer B ψ z ≠ 0 := left_ne_zero_of_mul (right_ne_zero_of_mul a)
    refine ⟨lt_of_not_ge fun g => j (Remove.vanish y g),?_,left_ne_zero_of_mul m⟩
    by_contra! l
    simp [Remove.outer,Remove.identity u l] at m

theorem recovered {m g j : Domain → ℝ} {i : Fin 6} (n : ℕ)
    (w : Coefficients T K R m g j)
    (l : 0 < B) (u : R ≤ B) (c : ContDiff ℝ ∞ ψ) (s : HasCompactSupport ψ)
    (p : 0 < h) (q : h ≤ Cone.cutoff n) (k : IsCompact K) :
    Integrable (reduced (planar r i) (angle i) m g j ψ (v.test n h i)) (region T K) ∧
    Tendsto (fun ρ => iterated T K (stage (planar r i) (diffusive (angle i)) m g j
      (v.tests n B h ρ ψ i))) (𝓝[>] 0)
        (𝓝 (iterated T K (reduced (planar r i) (angle i) m g j ψ (v.test n h i)))) := by
  apply Remove.recover l c s _ (w.zero u) (v.data n w (Remove.outer_test l c s) p q k)
  exact (ae_momentum T K).mono fun z a => (v.smooth n p i z a).differentiableAt (by simp)

end Family

end Wedge.Packet
end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Column.Change
