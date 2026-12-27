/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphRelProductLimitParticles

/-! # Kinetic balance with separated control and angular terms -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Pulse

open Fields MeasureTheory Set Filter Topology Metric Flight Flight.Species MaxwellGroup
open Average (Spacetime)
open Rel.Transfer Rel.Kernel.Local.Reaction
open PlasmaLean.Circular.Construction.Flow.Persist.Burn
open scoped NNReal ENNReal

namespace Sample

variable {q m : Fin 6 → ℝ} {T ρ M N P R δ : ℝ} {G : ℝ → Cell → Cell}
    {a : Source q T ρ M N P G} {rate : Fin 6 → ℝ → ℝ} {hr : ∀ i, Measurable (rate i)}
    {pm : ∀ i, 0 < m i} {k : MaxwellGroup.Kernel} {p : 0 ≤ T} {D : Flight.Field}
    {x₀ : Total} {u₀ : MaxwellGroup.State} {u : History T} {f : ℝ → Total}
    {φ : Weight} {A : ℝ}

theorem add_moment (h : Test φ) (t : ℝ) (x y : Total) :
    moment φ t (x+y) = moment φ t x + moment φ t y := by
  apply Complex.ofReal_injective
  rw [Complex.ofReal_add,← h.probe_eq,← h.probe_eq,← h.probe_eq,map_add]

/-- Each part of the signed source is continuous in duality with a compact
test. Its two constant loss shifts are allocated to the matching gains. -/
theorem split_net (r : Pulse a hr m pm k p D δ R x₀ u₀ u f)
    (h : Test φ) (A : ℝ) :
    (∫ t in (0:ℝ)..A, moment φ t (a.net hr δ t (f t))) =
      (∫ t in (0:ℝ)..A, moment φ t (a.spatial t (f t) - ρ • f t)) +
      (∫ t in (0:ℝ)..A, moment φ t ((RelJump.multi hr δ).generator 1 δ (f t))) := by
  have g : Continuous (fun t => (RelJump.multi hr δ).generator 1 δ (f t)) :=
    ((RelJump.multi hr δ).generator 1 δ).continuous.comp r.evolution.equation.cont
  have l : Continuous (fun t => a.spatial t (f t) - ρ • f t) := by
    have d : Continuous (fun t => a.net hr δ t (f t) -
        (RelJump.multi hr δ).generator 1 δ (f t)) := r.net_cont.sub g
    simpa only [Source.net,a.split,add_sub_cancel_right] using d
  simp_rw [Source.net,a.split,add_moment h]
  exact intervalIntegral.integral_add ((h.continuous_moment l).intervalIntegrable _ _)
    ((h.continuous_moment g).intervalIntegrable _ _)

/-- Finite pulse identity at a fixed interior prefix with an endpoint-zero
test. Translation affects the argument of the test only. -/
theorem split_identity (r : Pulse a hr m pm k p D δ R x₀ u₀ u f)
    (h : Test φ) (d : ∀ i, ContDiff ℝ 1 (φ i)) (l : A ∈ Icc 0 T)
    (off : ∀ i y, φ i (A,y) = 0) (c : Space) :
    0 = moment (offsetTest c φ) 0 x₀ +
      ((∫ t in (0:ℝ)..A, moment (offsetTest c φ) t (a.spatial t (f t) - ρ • f t)) +
      (∫ t in (0:ℝ)..A, moment (offsetTest c φ) t
        ((RelJump.multi hr δ).generator 1 δ (f t)))) +
      ∫ t in (0:ℝ)..A, moment (stream m q (E k p u) (B k p D u) (offsetTest c φ)) t (f t) := by
  have z : moment (offsetTest c φ) A (f A) = 0 := by
    simp [moment,eval,offsetTest,off]
  rw [← split_net r (offset_test c h) A,← r.test_identity (offset_smooth c d) l,z]

end Sample

end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Pulse
