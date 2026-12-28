/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialConductionPlanarMeterLimit

/-! # Face probes at arbitrary proper prefixes of the ten-second run -/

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
variable {r : ∀ n, MeteredRun w.v w.H x y ε par P₀ R₀ N Q L
      (Sensors.radial _ d₀ F hi) angle W (budget n) (scale n) (amp n)}

variable {X Y : Space}

theorem prefix_untouched
    (u : Realization T e M P D Z L w.a.p par angle H
      (plasmaSeed x e) (plasmaSeed y e))
    {B : ℝ → Space}
    (v : Realization T e M P D Z L w.a.p par angle B
      (plasmaSeed y e) (vacuumSeed (charges e)))
    (s : Shared x y M P) (hc : par.c = c) (hq : par.q = 0.01)
    (hz : 22 ≤ Z) (cap : P ≤ L) (ten : T ≤ 10) : Untouched u ∧ Untouched v := by
  have p : 0 < Z := by linarith
  have inner := round_inventory (inventory_exterior s.inner)
  have outer := round_inventory (inventory_exterior s.outer)
  constructor
  · filter_upwards [u.left_plasma_to ten hc hq cap s.inner p,
      u.right_plasma_to ten hc hq cap s.outer,Line.slab_interior T] with z l b t lo hi
    by_cases k : z.2 < 0
    · rw [abs_of_neg k] at lo hi
      obtain ⟨m,g⟩ := l (by linarith [t.2]) (by linarith)
      exact ⟨m.symm ▸ inner z.1,g⟩
    rw [abs_of_nonneg (not_lt.mp k)] at lo hi
    obtain ⟨m,g⟩ := b lo (by linarith [t.2])
    exact ⟨m.symm ▸ outer z.1,g⟩
  filter_upwards [v.left_plasma_to ten hc hq cap s.outer p,
    v.right_vacuum,Line.slab_interior T] with z l b t lo hi
  by_cases k : z.2 < 0
  · rw [abs_of_neg k] at lo hi
    obtain ⟨m,g⟩ := l (by linarith [t.2]) (by linarith)
    exact ⟨m.symm ▸ outer z.1,g⟩
  rw [abs_of_nonneg (not_lt.mp k)] at lo hi
  obtain ⟨m,g⟩ := b lo (by linarith [t.2])
  exact ⟨m.symm ▸ round_empty,g⟩

/-- Temporal L¹ convergence of one family of scalar readings to a
continuous current, with a uniform opening estimate and exact leading
coefficient. -/
structure Reading (T C b : ℝ) (F : ℕ → ℝ → ℝ) (g : ℝ → ℝ) : Prop where
  integrable : ∀ n, IntegrableOn (F n) (Ioc 0 T)
  continuous : ContinuousOn g (Icc 0 T)
  bound : ∀ t ∈ Icc 0 T, |g t| ≤ C*t^2
  limit : Tendsto (fun n => ∫ t in Ioc 0 T, |F n t - g t|) atTop (𝓝 0)
  coefficient : Tendsto (fun h => g h / h^2) (𝓝[>] 0) (𝓝 b)

theorem single_reading {F : ℕ → ℝ → ℝ}
    (i : ∀ n, IntegrableOn (F n) (Ioc 0 T))
    (u : Realization T e M P D Z L d par angle (step X Y) l r₀)
    (a : Launch l L) (b : Launch r₀ L) (quiet : Untouched u)
    (ten : T ≤ 10) (pz : 0 < Z)
    (law : ∀ i, ∃ α : ℝ, 0 ≤ α ∧ ∀ s, 0 < s → angle i s = α/s^3)
    (ceiling : ∀ t ∈ Icc 0 T, |drive d par e L angle (step X Y)
      (linePhase u.b u.g) t| ≤ C*t^2)
    (lim : Tendsto (fun n => ∫ t in Ioc 0 T, |F n t -
      signal e L (linePhase u.b u.g) t|) atTop (𝓝 0)) :
    Reading T C (seedImpulse l true X Y 1 + seedImpulse r₀ false X Y 1)
      F (drive d par e L angle (step X Y) (linePhase u.b u.g)) := by
  refine ⟨i,current_continuous u a b quiet ten,ceiling,?_,
    drive_limit u a b law pz (fun _ => rfl)⟩
  apply lim.congr'
  filter_upwards with n
  refine integral_congr_ae ?_
  filter_upwards [current_trace u a b quiet ten] with t h
  rw [h]

theorem Reading.pair {A B C D : ℝ} {f g : ℝ → ℝ} {F G : ℕ → ℝ → ℝ}
    (a : Reading T A C F f) (b : Reading T B D G g) {u v : ℝ}
    (p : 0 ≤ u) (q : 0 ≤ v) :
    Reading T (u*A+v*B) (u*C+v*D)
      (fun n t => u*F n t + v*G n t) (fun t => u*f t + v*g t) := by
  refine ⟨fun n => ((a.integrable n).const_mul u).add ((b.integrable n).const_mul v),
    (continuousOn_const.mul a.continuous).add (continuousOn_const.mul b.continuous),
    ?_,?_,?_⟩
  · intro t h
    apply (abs_add_le _ _).trans
    rw [abs_mul,abs_mul,abs_of_nonneg p,abs_of_nonneg q,add_mul,mul_assoc,mul_assoc]
    exact add_le_add (mul_le_mul_of_nonneg_left (a.bound t h) p)
      (mul_le_mul_of_nonneg_left (b.bound t h) q)
  · have l := (a.limit.const_mul u).add (b.limit.const_mul v)
    rw [mul_zero,mul_zero,add_zero] at l
    refine squeeze_zero (fun _ => integral_nonneg fun _ => abs_nonneg _) ?_ l
    intro n
    have j : IntegrableOn f (Ioc 0 T) := (a.continuous.integrableOn_compact isCompact_Icc).mono_set Ioc_subset_Icc_self
    have k : IntegrableOn g (Ioc 0 T) := (b.continuous.integrableOn_compact isCompact_Icc).mono_set Ioc_subset_Icc_self
    have c := ((a.integrable n).sub j).abs.const_mul u
    have d := ((b.integrable n).sub k).abs.const_mul v
    simp only [Pi.sub_apply] at c d
    rw [← integral_const_mul,← integral_const_mul,← integral_add c d]
    apply integral_mono ((((a.integrable n).const_mul u).add
      ((b.integrable n).const_mul v)).sub ((j.const_mul u).add (k.const_mul v))).abs (c.add d)
    intro t
    simp only [Pi.add_apply,Pi.sub_apply]
    rw [show u * F n t + v * G n t - (u * f t + v * g t) =
      u * (F n t - f t) + v * (G n t - g t) by ring]
    apply (abs_add_le _ _).trans
    rw [abs_mul,abs_mul,abs_of_nonneg p,abs_of_nonneg q]
  simp only [add_div,mul_div_assoc]
  exact (a.coefficient.const_mul u).add (b.coefficient.const_mul v)

end Opening

end Conduction.PlanarResponse
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
