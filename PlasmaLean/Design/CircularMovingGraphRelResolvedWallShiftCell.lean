/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedWallShiftStart

/-! # Exponential control conditional on the starting record -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
open Fields MeasureTheory Set Filter Topology Metric
open Bath.Burn Bath.Burn.Rel
open scoped NNReal ENNReal ContDiff RealInnerProductSpace
open Layer Flight.Species Kernel
namespace Matched.Resolved

open Rel.Mild Mild.Pulse Spatial Cuts MaxwellGroup
open scoped Interval
namespace WallDiffusion
open Gross.Tree.Kinetic
open Gross Gross.Tree Transition
open Orbit.Magnetic
open Rel.Collision (H H_pos H_sq H_lipschitz timelike)

variable {W D : Set Space} {y : SI.System W} {i : Fin 4}
    {m r α M P : ℝ} {p q x : Space} {χ : Space → ℝ}

open WallBirth Bath.Burn.Retain
variable {d l : ℝ} {S : Set Space}


variable {Q E : Measure Book} {K β N : ℝ} {A U : Set Space}

variable {G : Set Book}

theorem exponential_start (b : Cuts.Regular D) (q : Process D y i Q)
    (s : ContDiff ℝ ∞ χ) (g : Localized χ S d) (hp : 0 < P)
    (hd : 0 < d) (hm : 0 ≤ M) (hl : 1 ≤ l) (t : expPrice i P d M l ≤ α)
    (a : Rate y i α) (h : Support D y i P)
    (m : ∀ᵐ z ∂occupied D y i 0 10, ‖lorentz y i z‖ ≤ M)
    (e : ∀ t : I, MeasurableSet[available t] G)
    (v : ∀ᵐ z ∂Q.restrict G, χ (z first).2.1 = 0)
    (j : ∀ z ∈ U, χ z = 1) :
    arrivals (Q.restrict G) U ≤ Q.real G * (3 * Real.exp (-l / 2)) := by
  have u := zero_le_one.trans hl
  have r := (expPrice_pos i hp hd hm u).trans_le t
  have k : baseExp y i χ l α P ∈ tests y i :=
    corrected_mem y i (rising_smooth s l) α (gain_pos r) _
  have w : ∀ᵐ z ∂Q.restrict G, barrierExp l χ ((z first).1,(z first).2.1) ≤
      Real.exp (-l / 2) := by
    filter_upwards [v, ae_restrict_of_ae q.histories] with z h₀ a₀
    have e : travel z 0 = z first := by simpa only [instant_first] using a₀.2.1 first
    have o := a₀.2.2.2.2.2.1 0 (by norm_num [I])
    rw [e] at o
    exact barrierExp_base o.1.1 u h₀
  refine q.discounted_start (V:=barrierExp l χ) (b:=l / 40) b (Ledger.timed k (timeFactor_smooth l))
    (fun _ => (barrierExp_pos _ _ _).le) (by positivity) ?_ ?_ e w
      (fun z hz f => barrierExp_wall hz.1.2 u (j z.2.1 f))
  · intro z _
    obtain ⟨v,w⟩ := base_compare y s g hp hd hm u t z
    have n : 0 ≤ timeFactor l z.1 := (Real.exp_pos _).le
    dsimp only [barrierExp]
    constructor <;> linarith only [mul_le_mul_of_nonneg_left v n, mul_le_mul_of_nonneg_left w n]
  filter_upwards [h, m] with z hz j
  have v := (base_compare y s g hp hd hm u t z).1
  have w := base_drift s g hp hd hm hl t a z hz j
  have n : 0 ≤ timeFactor l z.1 := (Real.exp_pos _).le
  dsimp only [barrierExp]
  rw [timeFactor_deriv]
  linarith only [mul_le_mul_of_nonneg_left v (mul_nonneg u n), mul_le_mul_of_nonneg_left w n]

/-- A single record with a displacement of at least δ from its own entry
at some time. A record can start after time zero. -/
def excursion (δ : ℝ) := {z : Book | ∃ t ∈ I,
  δ ≤ dist (particlePosition z t) (z first).2.1}

def origin (z : Book) : Space := (z first).2.1

theorem one_cell (b : Cuts.Regular D) (q : Process D y i Q)
    (hp : 0 < P) (hd : 0 < d) (hm : 0 ≤ M) (hl : 1 ≤ l)
    (t : expPrice i P d M l ≤ α) (a : Rate y i α) (h : Support D y i P)
    (m : ∀ᵐ z ∂occupied D y i 0 10, ‖lorentz y i z‖ ≤ M)
    (e : ∀ t : I, MeasurableSet[available t] G) (c : Space)
    (v : ∀ᵐ z ∂Q.restrict G, origin z ∈ ball c (d / 2)) :
    (Q.restrict G).real (excursion (2 * d)) ≤ Q.real G * (3 * Real.exp (-l / 2)) := by
  have := q.finite
  let A := closedBall c (d / 2)
  let U := {x | 3 * d / 2 ≤ dist x c}
  have k : IsCompact A := isCompact_closedBall ..
  have g : ∀ x ∈ U, ∀ y ∈ A, d ≤ dist x y := by
    intro x j y s
    change 3 * d / 2 ≤ dist x c at j
    linarith only [j,mem_closedBall.mp s,dist_triangle x y c]
  obtain ⟨_,s,r,_⟩ := gap_barriers k hd g
  have u := exponential_start b q s.smooth (localized k hd).2 hp hd hm hl t a h m e
    (v.mono fun _ hz => (s.zero _ (ball_subset_closedBall hz)).eq_of_nhds)
    (U:=U) (fun _ hz => (r _ hz).eq_of_nhds)
  refine le_trans ?_ u
  unfold arrivals
  refine ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae ?_)
  filter_upwards [v] with z j w
  obtain ⟨t,h₀,p⟩ := w
  refine ⟨t,h₀,?_⟩
  change 3 * d / 2 ≤ dist (particlePosition z t) c
  change 2 * d ≤ dist (particlePosition z t) (origin z) at p
  linarith only [mem_ball.mp j,p,dist_triangle_right (particlePosition z t) (origin z) c]

end WallDiffusion
end Matched.Resolved
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
