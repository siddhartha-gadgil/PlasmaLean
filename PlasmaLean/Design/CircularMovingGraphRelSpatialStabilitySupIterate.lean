/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialStabilitySupElectric

/-! # Iteration across concentric backward light cones -/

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


variable {J' Z ε : ℝ}

theorem Quiet.shrink (d : Quiet b J A k u₀) (j : J' ≤ J) : Quiet b J' A k u₀ :=
  fun t ht x hx => d t ht x (ball_subset_ball (sub_le_sub_right j _) hx)

theorem ZoneClose.shrink {v : Cell} (d : ZoneClose (ball b J) I x v) (j : J' ≤ J) :
    ZoneClose (ball b J') I x v :=
  d.mono fun _ h y => h (ball_subset_ball j y)

theorem FieldBound.mono (d : FieldBound b J A l E D) (j : J' ≤ J) (k : E ≤ U) :
    FieldBound b J' A l U D :=
  fun t ht x hx => (d t ht x (ball_subset_ball (sub_le_sub_right j _) hx)).trans
    (mul_le_mul_of_nonneg_right k (Real.exp_pos _).le)

def error (Z I X : ℝ) (n : ℕ) := (2*Z+1)*I+(1/2)^n*X

theorem error_step (pz : 0 ≤ Z) (pi : 0 ≤ I) (px : 0 ≤ X)
    (pl : 0 < l) (w : 2*Z ≤ l) (n : ℕ) :
    Z*(I+(I+error Z I X n)/l) ≤ error Z I X (n+1) := by
  have v : 0 ≤ I+error Z I X n := by unfold error; positivity
  have j : Z*((I+error Z I X n)/l) ≤ (I+error Z I X n)/2 := by
    rw [← mul_div_assoc,div_le_iff₀ pl]
    linarith only [mul_le_mul_of_nonneg_right w v]
  rw [mul_add]
  refine (add_le_add le_rfl j).trans ?_
  unfold error
  rw [pow_succ]
  exact le_of_eq (by ring)

theorem Background.nonneg (r : Background a h m pm k p D δ R x₀ u₀ u f A C L S X) : 0 ≤ X := by
  obtain ⟨H,_,x⟩ := r.fixed
  exact zero_le_one.trans ((size_one _ _ _ _ _).trans (x 0 ⟨le_rfl,r.start⟩))

theorem Responds.iterate (y : Responds m q pm h L S X K W Z)
    (z : Sensitivity G ρ C L Y q K W) (d : Benchmark G ρ A C L Y V₀)
    (r : Background a h m pm k p D δ R x₀ u₀ u f A C L S X)
    (g : Gauss u₀) (pε : 0 ≤ ε) (j : k.UnitAt ε) (q₀ : Quiet b J A k u₀)
    (i : ZoneClose (ball b J) I (f 0) (V₀ 0))
    (pi : 0 ≤ I) (pz : 0 ≤ Z) (pl : K+W < l) (w : 2*Z ≤ l) (n : ℕ) :
    FieldBound b (J-n*(2*ε)) A l (error Z I X n) (Species.E k p u) := by
  have px := r.nonneg
  have l₀ := (add_nonneg z.nonneg z.pos).trans_lt pl
  induction n with
  | zero =>
    obtain ⟨H,_,x⟩ := r.fixed
    intro t ht a _
    have e := ((observedE k p u t).norm_coe_le_norm a).trans
      ((Retarded.size_E k p u H t).trans (x t ht))
    refine e.trans ?_
    simp only [error,pow_zero,one_mul]
    apply le_trans (le_add_of_nonneg_left (show 0 ≤ (2*Z+1)*I by positivity))
    exact le_mul_of_one_le_right (by positivity)
      (Real.one_le_exp (mul_nonneg l₀.le ht.1))
  | succ n ih =>
    have h₀ : J-n*(2*ε) ≤ J := sub_le_self _ (by positivity)
    have a := y z d r g pε j (q₀.shrink h₀) (i.shrink h₀) ih pi
      (by unfold error; positivity) pl
    refine a.mono (le_of_eq ?_) (error_step pz pi px l₀ w n)
    push_cast
    ring

end Supremum

end Stability

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
