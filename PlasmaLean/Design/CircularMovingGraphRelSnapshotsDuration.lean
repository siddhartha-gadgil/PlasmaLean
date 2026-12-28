/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSnapshotsInventory

/-! # A bound proportional to the duration for the packed tests -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
open Bath.Burn Bath.Burn.Rel Rel.Mild
open Fields MeasureTheory Set Filter Topology Metric Flight Flight.Species Real
open scoped RealInnerProductSpace Interval
namespace Conduction.PlanarResponse
open Planar.Line Rel.Average Rel.Collision

open Planar Planar.Kinetic
open scoped ContDiff
open Rel.Kernel Rel.Kernel.Local Rel.Kernel.Local.Reaction Column Column.Change
open Column.Change.Kato
namespace Opening
open Conduction.Transit

variable {T e M P D Z L : ℝ} {d : Calibrated} {par : Parameters}
    {angle : Fin 6 → ℝ → ℝ} {H : ℝ → Space} {l r₀ : Seed (charges e)}
    {h C R U : ℝ} {z : ℝ × ℝ} {v : ℝ} {i : Fin 6}

open Pulse Pulse.Discrepancy Pulse.Discrepancy.Rays Pulse.Discrepancy.Rays.Maxwell
open Column.Sheet CoilControl MaxwellGroup RelBackground
open Rel.Transfer (Sensors)
open Spatial
variable {τ b c ε P₀ R₀ N Q Λ tol : ℝ} {s : Sensors}
    {w : Device τ b} {x : Zone w.a c 1} {y : Zone w.a c 0.9}
    {W : Set Space} {Ψ : Space ≃ₜ Space} {j : CurvedFace} {q : AnglePoint}



variable (r : MeteredRun w.v w.H x y ε par P₀ R₀ N Q L s angle W C Λ tol)
    {J : Set Space} {B : ℝ × ℝ → Space}


open GraphMetric.Cuts


variable {a₁ a₂ : ℝ}

theorem sum_duration (sg : Sample.Singular L angle) (pl : 0 < Λ)
    (p : Space) {S : ℝ} (p₀ : 0 ≤ a₁) (h : a₁ ≤ a₂) (tim : a₂ ≤ 10)
    {m : ℕ} (Y : Fin m → Set Space) (compact : ∀ i, IsCompact (Y i))
    (sub : ∀ i, Y i ⊆ closedBall 0 S) (d : Pairwise (fun i j => Disjoint (Y i) (Y j))) :
    (∑ i, ∫ t in Ioc a₁ a₂, snapshot r p (Y i) t) ≤ (a₂-a₁) * Transit.cost S := by
  have i (j : Fin m) := snapshot_int r h p₀ p (compact j)
  rw [← integral_finsetSum _ (fun j _ => i j)]
  refine (integral_mono_ae (integrable_finsetSum _ (fun j _ => i j))
    (integrable_const (Transit.cost S)) ?_).trans_eq ?_
  · filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    exact snapshot_sum r sg pl p ⟨p₀.trans ht.1.le,ht.2.trans tim⟩ Y compact sub d
  rw [setIntegral_const,Real.volume_real_Ioc,max_eq_left (sub_nonneg.mpr h),smul_eq_mul]

theorem packed_duration {A B h : ℝ} {m : ℕ} {f : ℕ → Fin m → ℝ} (p : 0 < h)
    (many : 1 ≤ (m:ℝ)*(3*h)) (l : ∀ i, Tendsto (fun n => f n i) atTop (𝓝 A))
    (sum : ∀ n, ∑ i, f n i ≤ B) (pos : 0 ≤ B) :
    A ≤ 3*h*B := by
  have lim := tendsto_finsetSum Finset.univ (fun i _ => l i)
  have q : (m:ℝ)*A ≤ B := by
    simpa only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
      using le_of_tendsto lim (.of_forall sum)
  by_cases s : 0 ≤ A
  · calc
      _ ≤ (m:ℝ)*(3*h)*A := le_mul_of_one_le_left s many
      _ = 3*h*((m:ℝ)*A) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left q (by positivity)
  exact (le_of_not_ge s).trans (by positivity)

end Opening

end Conduction.PlanarResponse
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
