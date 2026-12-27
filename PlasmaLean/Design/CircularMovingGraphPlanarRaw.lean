/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphPlanarControl

/-! # Physical source identities without auxiliary sensors -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Planar
open Fields MeasureTheory Set Filter Topology Real
open scoped RealInnerProductSpace ContDiff

open Metric
open Bath.Burn.Rel Bath.Burn.Rel.Flight Bath.Burn.Rel.Flight.Species
open Bath.Burn.Rel.Kernel.Local.Reaction
open Bath.Burn.Rel.Mild
open Average (V)
open scoped ENNReal
open Transfer
namespace Kinetic

/-- Visible assumptions for a single phase cell. The cutoff occurs in
the support of the input only. -/
structure Packed (P : Parameters) (C L : ℝ) (u : Cell) : Prop where
  nonneg : 0 ≤ C
  box : Box C u
  fuel : Ceiling fuels P.A u
  support : ∀ᵐ y ∂Species.μ, y.2 ∉ closedBall (0 : Space) L → u y = 0

variable {P : Parameters} {C L : ℝ} {u : Cell}
    {g : Fin 6 → ℝ × ℝ → Space → ℝ}

theorem PhaseBox.pack (h : PhaseBox C g) {z : ℝ × ℝ}
    (a : Ceiling fuels P.A (cellsOf L g z)) : Packed P C L (cellsOf L g z) := by
  have p : 0 ≤ C := le_trans ((h 0).2 z 0).1 ((h 0).2 z 0).2
  refine ⟨p,?_,a,?_⟩
  · filter_upwards [h.data z L] with y e
    by_cases j : y ∈ allSlots L
    · rw [e,crop,indicator_of_mem j]
      exact (h _).2 _ _
    rw [e,crop,indicator_of_notMem j]
    exact ⟨le_rfl,p⟩
  filter_upwards [h.data z L] with y e j
  rw [e,crop,indicator_of_notMem (show y ∉ allSlots L from fun a => j a.2)]

private def witness (C L : ℝ) (p : 0 ≤ C) :=
  Sensors.radial C p (max L (Collision.A+7000)) (le_max_right _ _)

private theorem Packed.identified (a : Packed P C L u) (b : Calibrated) :
    StoppedCell P (witness C L a.nonneg) L u ∧
    (∀ᵐ y ∂Species.μ, (witness C L a.nonneg).law b P u y = rawLaw b P u y) := by
  refine ⟨⟨a.box,a.fuel,a.support⟩, Sensors.raw_eq _ b P a.box a.fuel rfl ?_⟩
  filter_upwards [a.support] with y e
  by_cases v : y.2 ∈ closedBall (0:Space) L
  · rw [mem_closedBall,dist_zero_right] at v
    exact congrArg (fun r => r * u y)
      (Window.outer_plateau C a.nonneg _ y.2 (v.trans (le_max_left L (Collision.A+7000)))) |>.trans
      (one_mul _)
  simp [e v]

/-- Exact cancellation and the charged energy ceiling hold for the intrinsic
collision formula on arbitrary capped input distributions. -/
theorem Packed.source (a : Packed P C L u) (b : Calibrated) (e : ℝ) :
    (∫ y, rawLaw b P u y * charges e y.1 ∂Species.μ) = 0 ∧
    (∫ y, rawLaw b P u y * weight y ∂Species.μ) ≤ 3899 * P.rate := by
  obtain ⟨d,j⟩ := a.identified b
  constructor
  · refine Eq.trans (integral_congr_ae ?_) (law_charge b d e)
    filter_upwards [j] with y k
    rw [k]
  refine le_trans (le_of_eq (integral_congr_ae ?_)) (law_inventory b d)
  filter_upwards [j] with y k
  rw [k]

/-- Both gains and losses have uniformly bounded support at fixed input cap,
also in vacuum. This permits a single smooth test for all spacetime cells. -/
theorem raw_support (P : Parameters) (C L : ℝ) (p : 0 ≤ C) (b : Calibrated) :
    ∃ R ≥ L, ∀ u, Packed P C L u →
      ∀ᵐ y ∂Species.μ, y.2 ∉ closedBall (0:Space) R → rawLaw b P u y = 0 := by
  let s := witness C L p
  obtain ⟨r,d⟩ := shifted_reach P (p:=1) (Or.inl rfl) (s.theta b) P.loss
  let R := max L (max r Sensors.reach)
  have l : L ≤ R := le_max_left _ _
  have q : max r Sensors.reach ≤ R := le_max_right _ _
  refine ⟨R,l,?_⟩
  intro u a
  have k : ∀ᵐ y ∂Species.μ, y.2 ∉ closedBall (0:Space) R → u y = 0 :=
    a.support.mono fun _ m v => m (fun i => v (closedBall_subset_closedBall l i))
  have t := d 0 R ((le_max_left _ _).trans q) u k
  have g := (s.term b P 0).reach 0 R ((le_max_right _ _).trans q) u k
  have i := combined_eq P (s.theta b) (Sensors.shift P) a.fuel (s.gain b P) 0
  have j := Lp.coeFn_add (Mild.reaction P (s.theta b) 0 u) (s.gain b P 0 u)
  filter_upwards [k,t,g,i,j,s.law_eq b P 0 a.box,(a.identified b).2] with y f m n h z w a' v
  change s.law b P u y = _ at a'
  rw [← a',← w,← h,combined,z,Pi.add_apply]
  simp [Mild.reaction,f v,m v,n v]

end Kinetic
end PlasmaLean.Circular.Construction.Flow.Persist.Planar
