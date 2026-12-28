/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialStabilityShortfalls

/-! # Strict core slack before selecting the smallest cuts -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric

open Bath.Burn Bath.Burn.Rel Rel.Mild CoilControl
open Fields MeasureTheory Set Filter Topology Metric MaxwellGroup Flight Flight.Species RelJump
open Average (Spacetime)
open Rel.Kernel.Local.Reaction (Parameters)
open Rel.Transfer (Sensors)
open scoped NNReal ENNReal RealInnerProductSpace ContDiff
open Pulse.Discrepancy.Exterior Pulse.Exterior RelBackground Column
open Pulse.Discrepancy Pulse.Transport Column.Sheet Planar
open PlanarCap Rel.Kernel.Local.Reaction
open Pulse.Discrepancy.Comparison Column.Change
open Pulse.Discrepancy.Rays

variable {tol : ℝ}

variable {K : Set Space} {l : ℝ} {j : Jet K 0} {A₀ B₀ D₀ E₀ : AnglePoint → Space}
    {a : Rel.Kernel.Preparation} {c : ℝ} {H : Space → Space}
    {v : TraceVacuum l j A₀ B₀ D₀ E₀} {x : Rel.Kernel.Zone a c 1} {y : Rel.Kernel.Zone a c 0.9}
    {e T P₀ R N Q L : ℝ} {p : 0 ≤ T} {P : Parameters}
    {rate : Fin 6 → ℝ → ℝ}
    {i o : CurvedFace} {Ψ : Space ≃ₜ Space} {U V A W : Set Space}
    {μ p₁ p₂ β C₁ : ℝ} {M P' : ℝ} {I O : Set Space}
    {s : Sensors} {Λ : ℝ} {b : Space}
    {Y : Pulse.Exterior.Profile} {V' : ℝ → Cell}
    {u : ℝ → Space → Cell}

open Pulse SheetRun


namespace Stability

variable {d : CompleteRun v H x y e T p P P₀ R N Q L s rate Λ tol}

variable {pt : (0:ℝ) ≤ 10}
    {r : CompleteRun v H x y e 10 pt P P₀ R N Q L s rate Λ tol}
    {d J : ℝ}

open Cuts PhaseData Contract Rel.Transfer
variable {B : Set Space} {ε D F : ℝ} {σ : SI.System (Dilation.back (SI.light*Λ) ⁻¹' W)}
    {q : Survey v W B d D Λ} {electric : ℝ → ℝ → ℝ} {l' : PulseHistory 10}
    {t δ : ℝ}

open Burn.Operating
namespace Balancing

variable {z : ℝ}


theorem core_shape (q : Survey v W B d D Λ) (m : z ∈ Icc (0:ℝ) 1)
    (h : z ≤ q.tested.cuts.geometry.θ) :
    q.tested.cuts.geometry.core z = 10^20*volume.real (q.Z z) ∧
    q.tested.cuts.geometry.shell z = 0 := by
  rw [Geometry.core,min_eq_left h,Geometry.shell,max_eq_right (sub_nonpos.mpr h),mul_zero,
    q.tested.cuts.size _ m]
  change (10:ℝ)^20 * volume.real q.E * z = _ ∧ _
  exact ⟨by ring,rfl⟩

theorem shortfall_eq {b : ℝ → ℝ} {f : Reading} {cost : ℝ}
    {Z : Set Space} (fd : volume Z ≠ ⊤) (i : IntegrableOn (f t) Z) :
    mass Z (shortfall b cost f) t = volume.real Z * (10^20*b t - cost) - mass Z f t := by
  unfold mass shortfall
  rw [integral_sub (integrableOn_const fd) i,setIntegral_const,smul_eq_mul]

theorem core_slack {b : ℝ → ℝ} {f : Reading} {cost C β : ℝ}
    (hz : z ∈ Ioc (0:ℝ) 1) (h : z ≤ q.tested.cuts.geometry.θ)
    (i : IntegrableOn (gap v Λ x y u t) q.E)
    (l : Floor q x y u t C (b t) β (f t)) (k : reserve ≤ cost)
    (w : C*(∫ a in q.Z z, gap v Λ x y u t a) ≤ (cost/2)*volume.real (q.Z z)) :
    mass (q.Z z) (shortfall b cost f) t ≤ -(reserve/2*volume.real (q.Z z)) := by
  have m := Ioc_subset_Icc_self hz
  have e := l.cut i hz
  obtain ⟨a,g⟩ := core_shape q m h
  rw [a,g,zero_mul,add_zero] at e
  rw [shortfall_eq (q.tested.cuts.reg _ m).bd.measure_lt_top.ne
    (l.int.mono_set (q.tested.cuts.sub_E m)),mass]
  linarith only [e,w,mul_le_mul_of_nonneg_right k (show 0 ≤ volume.real (q.Z z) from measureReal_nonneg)]

theorem strict_inner (a₀ : Allowance F (4*δ))
    (m : z ∈ Ioc (0:ℝ) 1) (h : z ≤ q.tested.cuts.geometry.θ)
    (th : Spatial.Thermal σ a.p P u)
    (i : ∀ t ∈ Retain.I, IntegrableOn (gap v Λ x y u t) q.E)
    (w : ∀ t ∈ Retain.I, (∫ r in q.Z z, gap v Λ x y u t r) ≤ 3*δ*volume.real (q.Z z)) :
    Strict (q.Z z) (missed x σ (Operation.powers a.p P u) q.k) := by
  have e : 0 < volume.real (q.Z z) := by
    rw [q.tested.cuts.size z (Ioc_subset_Icc_self m)]
    exact mul_pos m.1 q.tested.cuts.geometry.pos
  refine ⟨reserve/2*volume.real (q.Z z),mul_pos (half_pos reserve_pos) e,missed_all ?_ ?_⟩
  · intro t ht
    apply core_slack m h (i t ht) (heat_floor th ht q (Operation.powers a.p P u)) (min_le_left ..)
    unfold halfHeat
    linarith only [mul_le_mul_of_nonneg_left (w t ht) heatCost_pos.le,
      mul_le_mul_of_nonneg_right a₀.heat e.le,mul_pos joule e]
  intro j t ht
  apply core_slack m h (i t ht) (number_floor th ht q j) (min_le_right ..)
  unfold halfCount
  linarith only [w t ht,mul_le_mul_of_nonneg_right a₀.count e.le,e]

end Balancing

end Stability

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
