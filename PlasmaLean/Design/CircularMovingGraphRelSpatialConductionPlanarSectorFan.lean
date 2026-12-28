/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialConductionPlanarSectorSpeed

/-! # Support of the normal current between the outgoing characteristics -/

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


variable {amp scale budget : ℕ → ℝ} {α : Fin 6 → ℝ}
    {d₀ : 0 ≤ par.A + 10*N} {F : ℝ} {hi : Rel.Collision.A+7000 ≤ F}

/-- Normal current vanishes outside the two characteristics up to
the given sampling radius. This is an almost-everywhere assertion. -/
def NormalFan (u : Realization T e M P D Z L d par angle H l r₀) (R : ℝ) : Prop :=
  ∀ᵐ z ∂Planar.slab T, z.1 ≤ |z.2| → |z.2| ≤ R → normalCurrent u z 2 = 0

private theorem fan_normal_round (u : Realization T e M P D Z L d par angle H l r₀)
    {z : ℝ × ℝ} (a : Round (cellsOf L (linePhase u.b u.g) z)) :
    normalCurrent u z 2 = 0 := by
  rw [normalCurrent,normal_current_phase u.solution.bounds.phase]
  exact Finset.sum_eq_zero (fun i _ => mul_eq_zero_of_right _ (a.test i (normalSpeed_odd L i)))

theorem prefix_normal
    (u : Realization T e M P D Z L w.a.p par angle H
      (plasmaSeed x e) (plasmaSeed y e))
    {B : ℝ → Space}
    (v : Realization T e M P D Z L w.a.p par angle B
      (plasmaSeed y e) (vacuumSeed (charges e)))
    (s : Shared x y M P) (hc : par.c = c) (hq : par.q = 0.01)
    (pos : 0 < Z) (hz : R + T ≤ Z) (cap : P ≤ L) (ten : T ≤ 10) : NormalFan u R ∧ NormalFan v R := by
  have inner := round_inventory (inventory_exterior s.inner)
  have outer := round_inventory (inventory_exterior s.outer)
  constructor
  · filter_upwards [u.left_plasma_to ten hc hq cap s.inner pos,
      u.right_plasma_to ten hc hq cap s.outer,Line.slab_interior T,off_characteristics T] with z l b t m eq hi
    have lo := lt_of_le_of_ne eq (Ne.symm m)
    by_cases k : z.2 < 0
    · rw [abs_of_neg k] at lo hi
      obtain ⟨h,_⟩ := l (by linarith [t.2]) (by linarith)
      exact fan_normal_round u (h.symm ▸ inner z.1)
    rw [abs_of_nonneg (not_lt.mp k)] at lo hi
    obtain ⟨h,_⟩ := b lo (by linarith [t.2])
    exact fan_normal_round u (h.symm ▸ outer z.1)
  filter_upwards [v.left_plasma_to ten hc hq cap s.outer pos,
    v.right_vacuum,Line.slab_interior T,off_characteristics T] with z l b t m eq hi
  have lo := lt_of_le_of_ne eq (Ne.symm m)
  by_cases k : z.2 < 0
  · rw [abs_of_neg k] at lo hi
    obtain ⟨h,_⟩ := l (by linarith [t.2]) (by linarith)
    exact fan_normal_round v (h.symm ▸ outer z.1)
  rw [abs_of_nonneg (not_lt.mp k)] at lo hi
  obtain ⟨h,_⟩ := b lo (by linarith [t.2])
  exact fan_normal_round v (h.symm ▸ round_empty)


variable {u : Realization T e M P D Z L d par angle H l r₀}

/-- The whole opening signal is captured by every translated section
with a one-unit margin beyond the front and inside the support test. -/
theorem NormalFan.shift (a : NormalFan u (R+1)) (wide : T+1 ≤ R) :
    ∀ᵐ t ∂volume.restrict (Ioc 0 T), ∀ y : ℝ, |y| ≤ 1 →
      (∫ r in Icc (-R) R, normalCurrent u (t,r+y) 2) =
        normalSignal e L (linePhase u.b u.g) t := by
  filter_upwards [Measure.ae_ae_of_ae_prod a,ae_restrict_mem measurableSet_Ioc] with t ht time y hy
  let f (z : ℝ) := normalCurrent u (t,z) 2
  let g := (Ioo (-t) t).indicator f
  have eq : (∫ r in Icc (-R) R, normalCurrent u (t,r+y) 2) =
      ∫ r in Icc (-R) R, g (r+y) := by
    refine integral_congr_ae ?_
    filter_upwards [ae_restrict_mem measurableSet_Icc,ae_restrict_of_ae
      ((measurePreserving_add_right volume y).quasiMeasurePreserving.ae ht)] with r hr k
    by_cases h : r+y ∈ Ioo (-t) t
    · rw [show g (r+y) = f (r+y) from indicator_of_mem h f]
    rw [show g (r+y) = 0 from indicator_of_notMem h f]
    exact k (not_lt.mp (fun m => h (abs_lt.mp m)))
      ((abs_add_le _ _).trans (add_le_add (abs_le.mpr hr) hy))
  have off (r : ℝ) (hr : r ∉ Icc (-R) R) : g (r+y) = 0 := by
    refine indicator_of_notMem (fun k => hr ?_) f
    obtain ⟨lo,hi⟩ := (show r+y ∈ Ioo (-t) t from k)
    exact ⟨by linarith [time.2,(abs_le.mp hy).2],by linarith [time.2,(abs_le.mp hy).1]⟩
  rw [eq,setIntegral_eq_integral_of_forall_compl_eq_zero off,integral_add_right_eq_self]
  exact integral_indicator measurableSet_Ioo

end Opening

end Conduction.PlanarResponse
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
