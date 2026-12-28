/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialStabilitySupProbe

/-! # Tangential cancellation against a signed local error -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric

open Bath.Burn Bath.Burn.Rel Rel.Mild CoilControl
open Fields MeasureTheory Set Filter Topology Metric MaxwellGroup Flight Flight.Species RelJump
open Average (Spacetime)
open Rel.Kernel.Local.Reaction (Parameters)
open Rel.Transfer (Sensors)
open scoped NNReal ENNReal RealInnerProductSpace ContDiff
open Mild.Pulse Pulse.Retarded MaxwellGroup.Kirchhoff
open Average (V V_smooth)

namespace Stability

namespace Supremum


variable {x₀ : Total} {T ρ P M N R J δ l B : ℝ}
    {G : ℝ → Cell → Cell} {m q : Fin 6 → ℝ} {pm : ∀ i, 0 < m i}
    {D H : Flight.Field} {a : Mild.Source q T ρ M N P G}
    {rate : Fin 6 → ℝ → ℝ} {h : ∀ i, Measurable (rate i)}
    {χ : Pulse.Weight} {Y : Pulse.Exterior.Profile} {V₀ : ℝ → Cell}
    {b : Space} {t : ℝ} {f g : ℝ → Total}

variable {A L I E K W U C : ℝ}

variable {F : Symbol} {c : Retarded.Profile} {κ : Space → ℝ}

variable {k : MaxwellGroup.Kernel} {p : 0 ≤ T}
    {u₀ : MaxwellGroup.State} {u : MaxwellGroup.History T}

open Rel.Kernel.Local.Reaction (allSlots)

variable {x : Total} {s S X : ℝ}


theorem tangent_bound (pm : ∀ i, 0 < m i) (e : Smooth F) (L : ℝ) :
    ∃ X ≥ 0, ∀ {b : Space} {J t C s : ℝ} {κ : Space → ℝ} {x : Total},
      Probe b J t κ → s ∈ Icc 0 t → 0 ≤ C → LocalBound (ball b (J-s)) C x → Cutoff L x →
      |∫ w : Ray, Pulse.moment (Retarded.light κ t w 0 (tangential m F)) s x ∂sphereLaw| ≤
        X*C := by
  obtain ⟨A,v,h⟩ := Retarded.tangent_bounds pm e L
  let Z := Species.μ.real (allSlots L)*A
  have z : 0 ≤ Z := by unfold Z; positivity
  refine ⟨sphereLaw.real univ*Z,by positivity,?_⟩
  intro b J t C s κ x a hs p u o
  simp only [Pulse.moment,eval,Retarded.light,Pi.zero_apply,mul_zero,zero_add,tangential]
  rw [tangent_phase_parts pm e a.smooth a.compact o (t-s),abs_neg,← Real.norm_eq_abs]
  refine (norm_integral_le_of_norm_le (integrable_const (Z*C)) ?_).trans_eq ?_
  · filter_upwards with w
    rw [Real.norm_eq_abs]
    apply a.phase hs p u o w v
    intro z hz
    rw [norm_mul,Real.norm_eq_abs,Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left (h _ _ (mem_closedBall_zero_iff.mp hz) w).2 (abs_nonneg _)
  rw [integral_const,smul_eq_mul,mul_assoc (sphereLaw.real univ)]

end Supremum

end Stability

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
