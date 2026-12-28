/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialStabilitySafety

/-! # Verified inventories on every member of a lower chain -/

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


theorem within_inner (th : Spatial.Thermal σ a.p P u)
    (h : Observed q.tested.cuts (σ.signals (Operation.powers a.p P u)) σ.meter q.k
      (SI.light*Λ) tol electric l') (ha : a.Sharp)
    (m : z ∈ Ioc (0:ℝ) 1) (w : z ≤ q.tested.cuts.geometry.θ)
    (d : Within (q.Z z) (missed x σ (Operation.powers a.p P u) q.k) reserve) :
    Inventories q l' (x.reference ha) (y.reference ha) z := by
  classical
  have l := Ioc_subset_Icc_self m
  obtain ⟨k,g⟩ := core_shape q l w
  have fd : volume (q.Z z) ≠ ⊤ := (q.tested.cuts.reg _ l).bd.measure_lt_top.ne
  have sub := q.tested.cuts.sub_E l
  have pp : 0 ≤ volume.real (q.Z z) := measureReal_nonneg
  constructor
  · intro t ht
    have e := d _ (Finset.mem_insert_self ..) t ht
    have i := (heat_floor (x:=x) (y:=y) th ht q (Operation.powers a.p P u)).int.mono_set sub
    rw [shortfall_eq fd i] at e
    have a := mul_le_mul_of_nonneg_right (show reserve ≤ halfHeat from min_le_left ..) pp
    rw [h.thermal_integral m ht,Retain.Reference.heat,Geometry.count,k,g]
    change Fusion.keV * (10^20 * volume.real (q.Z z)) * x.measured t +
      Fusion.keV * 0 * y.measured t - _ ≤ _
    unfold halfHeat at a e
    unfold mass at e
    linarith only [e,a]
  intro t ht j
  have b : shortfall (x.number j) halfCount (σ.u (position j)).number ∈
      missed x σ (Operation.powers a.p P u) q.k := by
    unfold missed
    exact Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ (in_triplet j))
  have e := d _ b t ht
  have i := (number_floor (x:=x) (y:=y) th ht q j).int.mono_set sub
  rw [shortfall_eq fd i] at e
  have a := mul_le_mul_of_nonneg_right (show reserve ≤ halfCount from min_le_right ..) pp
  rw [h.recorded.particles z m t ht,Retain.Reference.particles,Geometry.count,k,g]
  change 10^20*volume.real (q.Z z)*x.number j t + 0*y.number j t - _ ≤
    mass (q.Z z) (σ.u (position j)).number t
  unfold halfCount at a e
  linarith only [e,a]

end Balancing

end Stability

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
