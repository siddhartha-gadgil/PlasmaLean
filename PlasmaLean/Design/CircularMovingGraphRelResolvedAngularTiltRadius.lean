/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphRelResolvedAngularTiltTangentScale

/-! # Rate-independent costs at each momentum radius -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Pulse

open Fields MeasureTheory Set Filter Topology Metric Flight Flight.Species MaxwellGroup
open Average (Spacetime)
open Rel.Transfer Rel.Kernel.Local.Reaction
open PlasmaLean.Circular.Construction.Flow.Persist.Burn
open scoped NNReal ENNReal

namespace Retarded

open MaxwellGroup.Kirchhoff
open Average (V V_smooth)
open scoped RealInnerProductSpace ContDiff

namespace Tilt

open RelJump

open Tail

variable {q m : Fin 6 → ℝ} {T ρ M N P R δ : ℝ} {G : ℝ → Cell → Cell}
    {a : Source q T ρ M N P G} {rate : Fin 6 → ℝ → ℝ} {h : ∀ i, Measurable (rate i)}
    {pm : ∀ i, 0 < m i} {k : MaxwellGroup.Kernel} {p : 0 ≤ T} {D : Flight.Field}
    {x₀ : Total} {u₀ : MaxwellGroup.State} {u : History T} {f : ℝ → Total}
    {r : Pulse a h m pm k p D δ R x₀ u₀ u f}
    {A L C U V₀ H S J t X Y ξ : ℝ} {K : Space → ℝ} {d : Space → ℝ}
    {b : Symbol} {c : Profile} {g : Kernel} {η θ : ℝ → ℝ}

structure Radius (m : Fin 6 → ℝ) (b : Symbol) (c : Profile) (R X : ℝ) : Prop where
  one : 1 ≤ X
  start : ∀ i (w : Ray) (v : Space), ‖v‖ ≤ R →
    |c i v| ≤ X ∧ |normal m b i w v| ≤ X ∧ ‖fderiv ℝ (normal m b i w) v‖ ≤ X ∧
      |kappa (tangent m b i v) w| ≤ X
  move : ∀ {g : Kernel}, Regular g → ∀ ξ i (w : Ray) v, ‖v‖ ≤ R → ∀ B : ℝ,
    |g ξ i w v| ≤ B → ‖fderiv ℝ (fun y => g ξ i y v) (w:Space)‖ ≤ B →
      |kappa (tangent m (directed m g ξ) i v) w| ≤ X * B

theorem radius_exists (pm : ∀ i, 0 < m i) (e : Smooth b) (cc : ∀ i, Continuous (c i)) (R : ℝ) :
    ∃ X, Radius m b c R X := by
  obtain ⟨x,hx,i⟩ := normal_bounds pm e cc R
  obtain ⟨y,hy,j⟩ := tangent_bounds pm e R
  obtain ⟨z,hz,k⟩ := tangent_cost_exists pm R
  refine ⟨x+y+z,by linarith,?_,?_⟩
  · intro i₀ w v hv
    obtain ⟨u,l,n⟩ := i i₀ w v (mem_closedBall_zero_iff.mpr hv)
    have h₀ := (j i₀ v hv w).2
    exact ⟨u.trans (by linarith),l.trans (by linarith),n.trans (by linarith),h₀.trans (by linarith)⟩
  intro g s ξ i w v h B p d
  exact (k s ξ i w v h B p d).trans (mul_le_mul_of_nonneg_right
    (le_add_of_nonneg_left (by positivity)) ((abs_nonneg _).trans p))

def initialCap (A X Y V₀ : ℝ) (d : Space → ℝ) (v : Space) :=
  if ‖v‖ ≤ A then d v + X else V₀ + Y

def runningCap (A X Y : ℝ) (d : Space → ℝ) (η θ : ℝ → ℝ) (ξ : ℝ) (v : Space) :=
  if ‖v‖ ≤ A then X * (d v * η ξ) else Y * θ ξ

def initialCost (A X U : ℝ) := U + volume.real (closedBall (0:Space) A) * X


end Tilt
end Retarded
end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Pulse
