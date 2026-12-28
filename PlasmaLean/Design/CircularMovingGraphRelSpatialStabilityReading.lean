/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialStabilityResolved

/-! # Lipschitz representatives of activated fusion observables -/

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

open Rel.Transfer

/-- A Lipschitz bound on the full cell space. Its restriction to
physical cells agrees with the actual six-species reaction meter. -/
def cost (s : Sensors) (b : Calibrated) (P : Parameters) (B : ℝ) : ℝ≥0 :=
  P.momentLip 1 B + (s.theta b).L * (B*P.rate).toNNReal

def reading (s : Sensors) (b : Calibrated) (P : Parameters) (W : Space × Space → ℝ) (v : Cell) :=
  (s.theta b).value 0 v * score P W v

theorem reading_lip {W : Space × Space → ℝ} {B : ℝ} (o : Observable P W B)
    (s : Sensors) (b : Calibrated) : LipschitzWith (cost s b P B) (reading s b P W) := by
  have p : 0 ≤ B * P.rate := mul_nonneg o.nonneg P.nonneg.2.2.2
  apply LipschitzWith.of_dist_le_mul
  intro u v
  let f := (s.theta b).value 0
  let g : Cell → ℝ := score P W
  have a : ‖f u‖ ≤ 1 := (Real.norm_of_nonneg ((s.theta b).bound 0 u).1).trans_le
    ((s.theta b).bound 0 u).2
  have c : ‖g v‖ ≤ B * P.rate := (Real.norm_of_nonneg (o.cap v).1).trans_le (o.cap v).2
  have d : ‖f u - f v‖ ≤ ((s.theta b).L:ℝ) * ‖u-v‖ :=
    ((s.theta b).lip 0).norm_sub_le _ _
  have e : ‖g u - g v‖ ≤ (P.momentLip 1 B:ℝ) * ‖u-v‖ :=
    (o.lip (Or.inl rfl)).norm_sub_le _ _
  rw [dist_eq_norm,dist_eq_norm]
  change ‖f u*g u - f v*g v‖ ≤ _
  rw [show f u*g u-f v*g v = f u*(g u-g v)+(f u-f v)*g v by ring]
  refine (norm_add_le ..).trans ?_
  rw [norm_mul,norm_mul]
  refine (add_le_add (mul_le_mul a e (norm_nonneg _) zero_le_one)
    (mul_le_mul d c (norm_nonneg _) (by positivity))).trans_eq ?_
  rw [cost,NNReal.coe_add,NNReal.coe_mul,Real.coe_toNNReal _ p]
  ring

theorem reading_eq {v : Cell} (h : Operation.Covered P s L v)
    (b : Calibrated) (W : Space × Space → ℝ) :
    reading s b P W v = rawGate b v * rawScore P W v := by
  rw [reading,h.gate b,score_raw P _ h.fuel]

theorem covered {v : Cell} (cfg : Settings s P M P' L c)
    (a : StoppedCell P s L v) : Operation.Covered P s L v := by
  refine ⟨a,cfg.fast,?_⟩
  filter_upwards [a.support] with y h
  by_cases v : y.2 ∈ closedBall (0:Space) L
  · rw [cfg.plateau _ v,one_mul]
  rw [h v,mul_zero]

theorem reference {n : ℝ} {z : Rel.Kernel.Zone a c n} {p : Inventory z}
    (cfg : Settings s P M P' L c) (h : p.Cover M P') {t : ℝ} (ht : t ∈ Icc 0 10) :
    Operation.Covered P s L (p.cell t) := by
  have r := cfg.ref h le_rfl
  have d : ∀ᵐ y ∂Species.μ, p.cell t y ∈ Icc 0 M := by
    filter_upwards [r.agrees _ ht] with y e
    rw [e]
    exact h.density t ht y
  refine covered cfg ⟨?_,?_,r.cap _ ht⟩
  · exact d.mono fun _ b => ⟨b.1,b.2.trans cfg.bv⟩
  exact d.mono fun _ b _ => ⟨b.1,b.2.trans cfg.bp⟩

theorem actual (cfg : Settings s P M P' L c) (a : P.A+10*N ≤ s.v.M)
    (tr : Traced r u) (t : ℝ) (z : Space) : Operation.Covered P s L (u t z) :=
  covered cfg ⟨(tr.box t z).mono a,tr.fuel t z,tr.support t z⟩

end Stability

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
