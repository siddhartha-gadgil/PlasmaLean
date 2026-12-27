/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelColumnKatoCombined

/-! # Removing the fixed-width errors in the planar comparison -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Column.Change.Kato
open Fields MeasureTheory Set Filter Topology Metric Real Planar
open scoped RealInnerProductSpace ContDiff
open Rel.Kernel Rel.Kernel.Local Rel.Kernel.Local.Reaction Flight Flight.Species

open Translate
variable {T e M P D Z L : ℝ} {d : Calibrated} {par : Parameters}
    {angle : Fin 6 → ℝ → ℝ} {H : ℝ → Space} {l r₀ : Seed (charges e)}
    (r : Realization T e M P D Z L d par angle H l r₀)
    {Q : Fin 6 → ℝ × ℝ → Space → ℝ} {α η N : ℝ}
    {χ W : ℝ → Y → ℝ} {K : Set Y}

theorem path_rhs (src : SourceRep T L d par (linePhase r.b r.g) Q)
    (b : ScalePath) (i : Fin 6) (c : Probe T K χ)
    (w : ContDiff ℝ 1 (Function.uncurry W)) (pα : 0 ≤ α)
    (s : ∀ x ∈ K, ‖x.2‖ ∈ Icc (2*η) N) (l : ∀ n, b.δ n < η)
    (u : Tendsto (fun n => ∫ t in Ioc 0 T, ∫ x in K,
      |driftError (speciesPhase r i t) (b.k n) (speciesFlow r i t) x|) atTop (𝓝 0))
    (v : ∀ j, Tendsto (fun n => ∫ t in Ioc 0 T, ∫ x in K,
      |spinError (speciesPhase r i t) (b.k n) (softRate α (b.δ n)) j x|^2)
      atTop (𝓝 0)) :
    Tendsto (fun j => ∫ t in Ioc 0 T, ∫ x,
      rhs j.1 χ W (source r Q i (b.a j.2*b.δ j.2) (b.δ j.2))
        (fun y => softRate α (b.δ j.2) y.2) (speciesFlow r i)
        (error r i α (b.a j.2*b.δ j.2) (b.δ j.2)) t x)
      stages (𝓝 (∫ t in Ioc 0 T, ∫ x, rhsRaw χ W (slice (Q i)) (speciesFlow r i) t x)) := by
  have k := c.compact
  have f := confined_phase r i
  have g := confined_source r src i
  have y := confined_flow r i
  obtain ⟨B,_,h⟩ := (confined (T:=T) c.smooth.continuous).bound k
  have a (n) : ContDiff ℝ ∞ (b.k n) := rectangle_smooth _ _
  have j (n) : HasCompactSupport (b.k n) :=
    rectangle_compact (mul_pos (b.window n).1 (b.positive n)) (b.positive n)
  have d₁ (n) := g.smooth (a n).continuous (j n)
  have d₂ (n) := f.drift (a n) (j n) y
  have d₃ (n) := f.spin (a n) (j n) (species_local r i) (softRate_bound α (b.positive n))
    (softRate_smooth _ _).continuous
  have t := b.source src i k (n:=1) (Or.inl rfl)
  simp only [pow_one] at t
  obtain ⟨fin,lim⟩ := combined k B (N^3/α)
    (fun n => ((d₁ n).sub g).through continuous_abs)
    (fun n => (d₂ n).through continuous_abs)
    (fun n r => ((d₃ n r).through continuous_abs).pow 2) t u v
  have raw := rhs_conf y g c w
  have cv (n) R := cr (C:=error r i α (b.a n*b.δ n) (b.δ n)) y w R
    ((d₁ n).add (d₂ n)) c (d₃ n) (inv_rate α (b.δ n))
  rw [← box_off k raw (fun t x hx => by simp [rhsRaw,c.off _ x hx])]
  refine Tendsto.congr' ?_ (transfer
    (F:=fun j z => rhs j.1 χ W (source r Q i (b.a j.2*b.δ j.2) (b.δ j.2))
      (fun x => softRate α (b.δ j.2) x.2) (speciesFlow r i)
      (error r i α (b.a j.2*b.δ j.2) (b.δ j.2)) z.1 z.2)
    (box_int k raw) lim ?_)
  · filter_upwards with m
    exact box_off k (cv m.2 m.1) (fun t x hx => by simp [rhs,cost,c.off _ x hx])
  filter_upwards [stage_left.eventually (eventually_gt_atTop 0)] with m hm
  refine ⟨box_int k (cv m.2 m.1),fin m,?_⟩
  filter_upwards [box_mem T k] with z hz
  have d := s z.2 hz.2
  exact penalty_point (Q:=Q) (a:=b.a m.2*b.δ m.2) (W:=W) (χ:=χ)
    r i pα (b.positive m.2) z.1 z.2 (by rw [← Real.norm_eq_abs]; exact h _ hz.1 _ hz.2)
    (by linarith [(l m.2),(b.positive m.2),d.1]) d.2 hm

end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Column.Change.Kato
