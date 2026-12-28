/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialStabilityTolerances

/-! # All-cut thermal and particle thresholds and signed transport -/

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

variable {η z : ℝ}

structure Inventories (q : Survey v W B d D Λ) (h : PulseHistory 10)
    (a b : Retain.Reference) (z : ℝ) : Prop where
  heat : ∀ t ∈ Retain.I, Retain.Reference.heat q.tested.cuts.geometry a b z t -
    0.9*Fusion.keV*q.tested.cuts.geometry.count z ≤ (h.volume z).energy t
  numbers : ∀ t ∈ Retain.I, ∀ i,
    Retain.Reference.particles q.tested.cuts.geometry a b z i t -
    0.002*q.tested.cuts.geometry.count z ≤ ((h.volume z).species i).inventory t

theorem Small.inventories (k : Small q x y u δ) (h : Observed q.tested.cuts (σ.signals (Operation.powers a.p P u)) σ.meter q.k
      (SI.light*Λ) tol electric l')
    (th : Spatial.Thermal σ a.p P u) (ha : a.Sharp)
    (hz : z ∈ Ioc (0:ℝ) 1) (b : Adequate q x y u z) :
    Inventories q l' (x.reference ha) (y.reference ha) z := by
  constructor
  · intro t ht
    exact (sub_le_sub_left (b t ht).1 _).trans (k.all_cuts h th ha hz ht).1
  intro t ht i
  exact (sub_le_sub_left (b t ht).2 _).trans ((k.all_cuts h th ha hz ht).2 i)

/-- Signed budget consequences for the original, unchanged design.
Neither the core nor the edge diagnostic enters this implication. -/
theorem inventories_transport {a b : Retain.Reference}
    (l : Retain.CutBalances l')
    (k : ∀ z ∈ Ioc (0:ℝ) 1, Inventories q l' a b z) :
    FinitePulseTransport (Retain.spatialTarget q.tested.cuts.geometry) l' := by
  let g := q.tested.cuts.geometry
  refine .of_profile_floors l.heat l.particles ?_ ?_
  · intro r hr t ht
    have p := (Retain.design_count_pos g hr).le
    change ((38*Fusion.keV*g.count r).toNNReal : ℝ) ≤ _
    rw [Real.coe_toNNReal _ (mul_nonneg (mul_nonneg (by norm_num) joule.le) p)]
    obtain ⟨c,s⟩ := g.weights hr
    refine le_trans ?_ ((k r hr).heat t ht)
    simp only [Retain.Reference.heat,Geometry.count]
    linarith only
      [mul_nonneg joule.le c.1,mul_nonneg joule.le s.1,
      mul_le_mul_of_nonneg_left (a.storage ht).le (mul_nonneg joule.le c.1),
      mul_le_mul_of_nonneg_left (b.storage ht).le (mul_nonneg joule.le s.1)]
  intro r hr t ht i
  have p := (Retain.design_count_pos g hr).le
  have pi : 0 ≤ Burn.Operating.charge i := by cases i <;> norm_num [Burn.Operating.charge]
  change ((Burn.Operating.charge i*g.count r).toNNReal : ℝ) ≤ _
  rw [Real.coe_toNNReal _ (mul_nonneg pi p)]
  obtain ⟨c,s⟩ := g.weights hr
  refine le_trans ?_ ((k r hr).numbers t ht i)
  simp only [Retain.Reference.particles,Geometry.count]
  linarith only [c.1,s.1,mul_le_mul_of_nonneg_left (a.number_margin ht i).le c.1,
    mul_le_mul_of_nonneg_left (b.number_margin ht i).le s.1]

end Stability

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
