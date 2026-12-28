/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialStabilitySupDriven

/-! # Local signed estimates for compact optical probes -/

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

variable {x : Total} {s S X : ℝ}


open Rel.Kernel.Local.Reaction (allSlots)

def Cutoff (L : ℝ) (x : Total) := ∀ᵐ z ∂ν, z.2.2 ∉ closedBall 0 L → x z = 0

structure Probe (b : Space) (J t : ℝ) (κ : Space → ℝ) : Prop where
  smooth : ContDiff ℝ 1 κ
  compact : HasCompactSupport κ
  mass : (∫ x, |κ x|) ≤ 1
  inside : Inside b J t κ

theorem Probe.doubled {ε : ℝ} (j : k.UnitAt ε) {y : Space}
    (hy : y ∈ ball b (J-2*ε-t)) : Probe b J t (Retarded.doubled k y) := by
  obtain ⟨d,e,f⟩ := doubled_ok k j y
  exact ⟨d,e,f.le,inside_doubled j hy⟩

theorem Probe.phase (a : Probe b J t κ) (hs : s ∈ Icc 0 t)
    (p : 0 ≤ C) (u : LocalBound (ball b (J-s)) C x) (o : Cutoff L x)
    (w : Ray) (v : 0 ≤ A) {y : Phase → ℝ}
    (l : ∀ z : Phase, z.2.2 ∈ closedBall (0:Space) L →
      ‖y z‖ ≤ |κ (z.1 - (t-s) • (w:Space))| * A) :
    |∫ z, x z * y z ∂ν| ≤ Species.μ.real (allSlots L) * A * C := by
  rw [mul_assoc]
  apply Retarded.phase_bound (a.smooth.continuous.integrable_of_hasCompactSupport a.compact) a.mass
    ((t-s) • (w:Space)) (mul_nonneg v p)
  · filter_upwards [o] with z m j
    rw [m j,zero_mul]
  filter_upwards [u] with z m j
  have d := l z j
  rw [norm_mul,mul_comm ‖x z‖,← mul_assoc]
  by_cases r : z.1 ∈ ball b (J-s)
  · exact mul_le_mul d ((Real.norm_eq_abs _).trans_le (m r)) (norm_nonneg _) (by positivity)
  rw [a.inside.zero hs w z.1 r,abs_zero,zero_mul] at d ⊢
  rw [d.antisymm (norm_nonneg _),zero_mul,zero_mul]

theorem ray_bound (pm : ∀ i, 0 < m i) (e : Smooth F) (L S : ℝ) :
    ∃ X ≥ 0, ∀ {b : Space} {J t C s : ℝ} {κ : Space → ℝ} {x : Total},
      Probe b J t κ → s ∈ Icc 0 t → 0 ≤ C → LocalBound (ball b (J-s)) C x → Cutoff L x →
      |t-s| ≤ S → ∀ w : Ray,
      |Pulse.moment (rayTest κ t w (Retarded.multiplier m F w)) s x| ≤ X*C := by
  obtain ⟨A,v,y⟩ := Retarded.Tail.ray_cost pm e L S
  refine ⟨Species.μ.real (allSlots L)*A,by positivity,?_⟩
  intro b J t C s κ x a hs p u o d w
  exact a.phase hs p u o w v (y t s d w)

end Supremum

end Stability

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
