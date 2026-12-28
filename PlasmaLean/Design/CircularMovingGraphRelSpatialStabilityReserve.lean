/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialStabilityDesignFloor

/-! # Instantaneous rate limits and the prefix alpha reserve -/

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

/-- The occupied rate tolerances can be met without control of the
observation bands or of the smallest transported inventories. -/
structure Powers (q : Survey v W B d D Λ) (x : Rel.Kernel.Zone a c 1)
    (y : Rel.Kernel.Zone a c 0.9) (h : PulseHistory 10) : Prop where
  birth : ∀ t ∈ Retain.I,
    (Burn.Operating.power q.tested.cuts.geometry q.ρ x.output y.output).rate t -
      0.0003*Fusion.keV*q.tested.cuts.geometry.count q.ρ ≤ h.fusion.rate t
  dep : ∀ t ∈ Retain.I,
    (h.volume 1).alphaDep.rate t ≤
      (Burn.Operating.power q.tested.cuts.geometry q.ρ x.deposited y.deposited).rate t +
      0.0003*Fusion.keV*q.tested.cuts.geometry.count q.ρ

theorem Small.rates (k : Small q x y u δ)
    (cfg : Settings s P M P' L c) (h : Column.Shared x y M P')
    (size : P.A+10*N ≤ s.v.M) (pm : 0 ≤ P.A+10*N)
    (tr : Traced r u)
    (h₀ : Observed q.tested.cuts (σ.signals (Operation.powers a.p P u)) σ.meter q.k
      (SI.light*Λ) tol electric l')
    (pl : 0 < Λ) (enough : powerCost s a.p P*δ ≤ 0.0003*Fusion.keV*lowerCount v) :
    Powers q x y l' := by
  have z := mul_le_mul_of_nonneg_left (q.occupied_floor pl)
    (mul_nonneg (by norm_num : (0:ℝ) ≤ 0.0003) joule.le)
  have m : powerCost s a.p P * ((SI.light*Λ)^3*δ) ≤
      0.0003*Fusion.keV*q.tested.cuts.geometry.count q.ρ := by
    linarith only [z,mul_le_mul_of_nonneg_left enough (pow_pos (mul_pos Spatial.light_pos pl) 3).le]
  constructor
  · intro t ht
    have w := h₀.recorded.fusion 1 Retain.full_cut t ht
    rw [q.tested.cuts.last] at w
    change l'.fusion.rate t = mass q.E (Operation.powers a.p P u).release t at w
    rw [w]
    have a := (abs_le.mp ((k.nuclear cfg h size pm tr ht).trans m)).1
    linarith only [a]
  intro t ht
  rw [h₀.recorded.dep 1 Retain.full_cut t ht,q.tested.cuts.last]
  exact sub_le_iff_le_add'.mp ((le_abs_self _).trans ((k.alpha cfg h size pm tr ht).trans m))

theorem Survey.ρ_pos (q : Survey v W B d D Λ) : q.ρ ∈ Ioc (0:ℝ) 1 :=
  ⟨q.tested.cuts.geometry.inner.trans q.tested.cuts.occupied_mem.1,q.tested.cuts.occupied_mem.2⟩

theorem Powers.reserve (e : Powers q x y l') (ha : a.Sharp) (ht : t ∈ Retain.I) :
    0.00038*Fusion.keV*q.tested.cuts.geometry.count q.ρ*t ≤
      Fusion.alphaEnergy/Fusion.fusionEnergy*l'.fusion.total t -
        (l'.volume 1).alphaDep.total t := by
  have ra : Fusion.alphaEnergy / Fusion.fusionEnergy = (3500:ℝ)/17589 := by
    norm_num [Fusion.alphaEnergy,Fusion.fusionEnergy,Fusion.keV]
  rw [ra]
  have f := Retain.prefix_error
    (p := Burn.Operating.power q.tested.cuts.geometry q.ρ x.output y.output) (q := l'.fusion)
    (fun s hs => sub_le_iff_le_add.mp (e.birth s hs)) ht
  have d := Retain.prefix_error e.dep ht
  have p := mul_nonneg (mul_nonneg joule.le
    (Retain.design_count_pos q.tested.cuts.geometry q.ρ_pos).le) ht.1
  have u := Retain.occupied_reserve (g := q.tested.cuts.geometry)
    (x.reference ha) (y.reference ha) q.ρ_pos ht
  simp only [Rel.Kernel.Zone.reference] at u
  linarith only [f,d,u,p]

end Stability

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
