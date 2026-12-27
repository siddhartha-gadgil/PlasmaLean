/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelColumnKatoInventoryData

/-! # Removing the fixed-width errors in the planar comparison -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Column.Change.Kato
open Fields MeasureTheory Set Filter Topology Metric Real Planar
open scoped RealInnerProductSpace ContDiff
open Rel.Kernel Rel.Kernel.Local Rel.Kernel.Local.Reaction Flight Flight.Species

open Pulse.Exterior

variable {T e M P D Z L : ℝ} {d : Calibrated} {par : Parameters}
    {α : Fin 6 → ℝ} {H : ℝ → Space} {l r₀ : Seed (charges e)}
    (r : Realization T e M P D Z L d par (fun i s => α i/s^3) H l r₀)
    {U V : ℝ → Cell} {X Y₀ : Pulse.Exterior.Profile}

/-- A physical reference with its chosen pointwise representatives. -/
structure Exterior (T P : ℝ) (U : ℝ → Cell) (X : Pulse.Exterior.Profile) : Prop where
  smooth : ∀ i, ContDiff ℝ 1 (X i)
  radial : Pulse.Exterior.Radial X
  cap : ∀ i t, t ∈ Icc 0 T → ∀ p : Space, P < ‖p‖ → X i (t,p) = 0
  slot : ∀ i t, ∀ᵐ p, U t (i,p) = X i (t,p)

theorem empty_exterior (T P : ℝ) : Exterior T P 0 0 :=
  ⟨fun _ => contDiff_const,fun _ _ _ _ _ => rfl,fun _ _ _ _ _ => rfl,
    fun i _ => species_ae (Lp.coeFn_zero ℝ 1 Species.μ) i⟩

theorem inventory_exterior {a : Preparation} {c N : ℝ} {z : Zone a c N}
    {b : Inventory z} (h : b.Cover M P) : Exterior 10 P b.cell b.profile :=
  ⟨b.smooth,b.radial,fun i t ht p hp => h.support t ht (i,p)
    (fun l => hp.not_ge (mem_closedBall_zero_iff.mp l)),fun i t => b.slot t i⟩

def Sides (X Y₀ : Pulse.Exterior.Profile) : Prop :=
  ∀ (R : ℝ), 2*L < R → ∀ σ : ℝ, |σ| = 1 → ∀ i,
    let F := rawD r i (reference ((if σ < 0 then X else Y₀) i))
    (∃ A J B : ℝ, Front.Data T R A J B Z σ i (actual r i) F) ∧ Strips T R σ F

theorem both (clear : 2*T < Z) (pos : ∀ i, 0 ≤ α i) (pl : 0 ≤ L) (cap : P ≤ L)
    (x : Exterior T P U X) (y : Exterior T P V Y₀)
    (off : ∀ᵐ u ∂Planar.slab T, u.1 < |u.2| → |u.2| < Z-u.1 →
      cellsOf L (linePhase r.b r.g) u = (if u.2 < 0 then U else V) u.1) :
    Sides r X Y₀ := by
  intro R wide σ sign i F
  have a : Exterior T P (if σ < 0 then U else V) (if σ < 0 then X else Y₀) := by
    split <;> assumption
  let B := (L + R/2)/2
  have p : 0 < B := by unfold B; linarith
  have h : 2*B < R := by unfold B; linarith
  have b : L < B := by unfold B; linarith
  have e : ∃ A J C : ℝ, Front.Data T R A J C Z σ i (actual r i) F := by
    refine data r i (α:=α i) (fun _ _ => rfl) (pos i) p h b (a.smooth i)
      (a.radial i) (fun t ht u hu => a.cap i t ht u ((cap.trans_lt b).trans_le hu)) clear sign ?_
    filter_upwards [off, Line.slab_interior T] with z hz ht lo hi
    have q : σ*z.2 = |z.2| := by
      rw [← one_mul |z.2|,← sign,← abs_mul,abs_of_pos (ht.1.trans lo)]
    have j : z.2 < 0 ↔ σ < 0 := by
      rcases (abs_eq (by norm_num : (0:ℝ) ≤ 1)).mp sign with j|j
      · rw [j,one_mul] at lo
        simp [j,not_lt.mpr (ht.1.trans lo).le]
      rw [j,neg_one_mul] at lo
      simp [j,show z.2 < 0 by linarith [ht.1]]
    rw [q] at lo hi
    rw [hz lo hi,if_congr j rfl rfl]
    exact a.slot i _
  obtain ⟨A,J,C,g⟩ := e
  exact ⟨⟨A,J,C,g⟩,strips r g⟩

end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Column.Change.Kato
