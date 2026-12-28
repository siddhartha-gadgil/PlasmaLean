/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSnapshotsPacking
public import PlasmaLean.Design.CircularMovingGraphRelColumnarPassage

/-! # Particle inventories on disjoint subsets of a fixed ball -/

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


variable {a₁ a₂ t : ℝ}

def snapshot (p : Space) (J : Set Space) (t : ℝ) :=
  ∫ x in J, carriers (r.cells t (x+p))

theorem snapshot_pos (p : Space) (J : Set Space) (t : ℝ) : 0 ≤ snapshot r p J t :=
  integral_nonneg fun _ => count_pos r _ _

theorem snapshot_ball (sg : Sample.Singular L angle) (pl : 0 < Λ)
    (p : Space) (S : ℝ) (ht : t ∈ Icc (0:ℝ) 10) :
    snapshot r p (closedBall 0 S) t ≤ Transit.cost S := by
  have k : (fun x => x + p) ⁻¹' closedBall p S = closedBall 0 S := by
    ext x
    simp [mem_closedBall,dist_eq_norm]
  have u := (measurePreserving_add_right volume p).setIntegral_preimage_emb
    (MeasurableEquiv.addRight p).measurableEmbedding (fun z => carriers (r.cells t z))
    (closedBall p S)
  rw [k] at u
  exact u.trans_le (ball_control r sg pl ht _ _)

theorem snapshot_sum (sg : Sample.Singular L angle) (pl : 0 < Λ)
    (p : Space) {S : ℝ} (ht : t ∈ Icc (0:ℝ) 10)
    {m : ℕ} (Y : Fin m → Set Space) (compact : ∀ i, IsCompact (Y i))
    (sub : ∀ i, Y i ⊆ closedBall 0 S) (d : Pairwise (fun i j => Disjoint (Y i) (Y j))) :
    ∑ i, snapshot r p (Y i) t ≤ Transit.cost S := by
  have a := (count_int r t).comp_add_right p
  unfold snapshot
  rw [← integral_iUnion_fintype (fun i => (compact i).measurableSet) d (fun _ => a.restrict)]
  exact (setIntegral_mono_set a.restrict (ae_of_all _ fun _ => count_pos r _ _)
    (ae_of_all _ fun _ e => iUnion_subset sub e)).trans (snapshot_ball r sg pl p S ht)

theorem snapshot_int (_h : a₁ ≤ a₂) (p₀ : 0 ≤ a₁) (p : Space) (c : IsCompact J) :
    IntegrableOn (snapshot r p J) (Ioc a₁ a₂) :=
  (count_local r a₂ c p).mono_set (Ioc_subset_Ioc_left p₀)

theorem snapshot_interval (h : a₁ ≤ a₂) (p₀ : 0 ≤ a₁) (p : Space) (c : IsCompact J) :
    (∫ t in Ioc a₁ a₂, snapshot r p J t) = meteredAmount r a₂ J p - meteredAmount r a₁ J p := by
  have i : IntervalIntegrable (snapshot r p J) volume 0 a₁ :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le p₀).mpr (count_local r _ c _)
  have j := (intervalIntegrable_iff_integrableOn_Ioc_of_le h).mpr (snapshot_int r h p₀ p c)
  have e := intervalIntegral.integral_add_adjacent_intervals i j
  rw [intervalIntegral.integral_of_le p₀,intervalIntegral.integral_of_le h,
    intervalIntegral.integral_of_le (p₀.trans h)] at e
  exact eq_sub_of_add_eq' e

end Opening

end Conduction.PlanarResponse
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
