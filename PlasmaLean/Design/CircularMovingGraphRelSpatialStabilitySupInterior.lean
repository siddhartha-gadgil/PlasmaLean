/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialStabilitySupIterate

/-! # Uniform interior Maxwell and phase stability at finite resolution -/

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


/-- Pointwise field and essential phase comparisons use the same constant. -/
def Interior (b : Space) (J A R : ℝ) (f : ℝ → Total) (V : ℝ → Cell) (D : Flight.Field) :=
  ∀ t ∈ Icc 0 A, ZoneClose (ball b (J-t)) R (f t) (V t) ∧
    ∀ x ∈ ball b (J-t), ‖D.val t x‖ ≤ R

def Uniform (m q : Fin 6 → ℝ) (pm : ∀ i, 0 < m i) (h : ∀ i, Measurable (rate i))
    (ρ A C L S X : ℝ) (G : ℝ → Cell → Cell) (V : ℝ → Cell)
    (Z : ℝ) :=
  ∀ {T M N P R δ : ℝ} {a : Mild.Source q T ρ M N P G}
    {k : MaxwellGroup.Kernel} {p : 0 ≤ T} {u : MaxwellGroup.History T}
    {D : Flight.Field} {x₀ : Total} {u₀ : MaxwellGroup.State} {f : ℝ → Total}
    {b : Space} {J J' I ε : ℝ},
    Background a h m pm k p D δ R x₀ u₀ u f A C L S X →
    Gauss u₀ → 0 ≤ ε → k.UnitAt ε → Quiet b J A k u₀ →
    ZoneClose (ball b J) I (f 0) (V 0) → 0 ≤ I →
    ∀ n : ℕ, J' ≤ J-n*(2*ε) →
    Interior b J' A (Z*(I+(1/2)^n)) f V (Species.E k p u)

/-- The price of each halving of the unknown exterior contribution is exactly
one doubled kernel radius. The constant precedes the two meshes and launch data. -/
theorem uniform_interior (pm : ∀ i, 0 < m i) (q : Fin 6 → ℝ)
    (h : ∀ i, Measurable (rate i)) (sg : Sample.Singular L rate) (S X : ℝ)
    (p : 0 ≤ C) (d : Benchmark G ρ A C L Y V₀) (u : Stable G) :
    ∃ Z > 0, Uniform m q pm h ρ A C L S X G V₀ Z := by
  obtain ⟨K,W,z⟩ := d.sensitivity p u q
  obtain ⟨Z,pz,y⟩ := electric_response pm q h sg S X K W
  let l := K+W+2*Z+1
  have pl : K+W < l := by unfold l; linarith
  have w : 2*Z ≤ l := by unfold l; linarith [z.nonneg,z.pos]
  have l₀ : 0 < l := (add_nonneg z.nonneg z.pos).trans_lt pl
  let M := 2*Z+2+|X|
  have pM : 0 < M := by unfold M; positivity
  refine ⟨M*Real.exp (l*S),by positivity,?_⟩
  intro T M₀ N P R δ a k p u D x₀ u₀ f b J J' I ε r g pε j q₀ i pi n cut
  have px := r.nonneg
  have v := y.iterate z d r g pε j q₀ i pi pz pl w n
  have pe : 0 ≤ error Z I X n := by unfold error; positivity
  have j' := i.shrink (sub_le_self J (show 0 ≤ (n:ℝ)*(2*ε) by positivity))
  have phase := z.kinetic d r.room r.pulse.evolution.equation r.start r.horizon r.step
    j' v pi pe pl
  intro t ht
  have c : (I+error Z I X n)*Real.exp (l*t) ≤
      M*Real.exp (l*S)*(I+(1/2)^n) := by
    rw [mul_right_comm M]
    apply mul_le_mul _ (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left
      (ht.2.trans r.stop) l₀.le)) (Real.exp_pos _).le (by positivity)
    unfold M error
    rw [abs_of_nonneg px]
    linarith only [mul_nonneg px pi,mul_nonneg
      (show 0 ≤ 2*Z+2 by positivity) (show 0 ≤ (1/2:ℝ)^n by positivity)]
  have e := ball_subset_ball (x := b) (sub_le_sub_right cut t)
  constructor
  · filter_upwards [phase t ht] with x hx h
    exact (hx (e h)).mono fun _ a => a.trans c
  intro x hx
  exact (v t ht x (e hx)).trans ((mul_le_mul_of_nonneg_right
    (le_add_of_nonneg_left pi) (Real.exp_pos _).le).trans c)

end Supremum

end Stability

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
