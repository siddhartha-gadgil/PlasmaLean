/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelDiscrepancyTubeEstimate
public import PlasmaLean.Design.CircularMovingGraphRelColumnWedgePacketBaseBound

/-! # The ordinary and corrected comparisons on a single tube -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Pulse
open Fields MeasureTheory Set Filter Topology Flight Flight.Species MaxwellGroup Metric
open scoped RealInnerProductSpace ContDiff NNReal ENNReal

open RelJump
open Average (Spacetime)

namespace Discrepancy

namespace Rotate

open Column Column.Change Column.Sheet Wedge Wedge.Remove Planar
open Rel.Kernel Rel.Kernel.Local.Reaction Translate
open Discrepancy.Comparison (zone form adjointLimit Absolute)

variable {T e B P N Z L : ℝ} {d : Calibrated} {par : Parameters}
    {angle : Fin 6 → ℝ → ℝ} {H : ℝ → Space} {l r₀ : Seed (charges e)}
    (c : Coordinates) (r : Realization T e B P N Z L d par angle H l r₀)
    {ρ ε K J R C : ℝ} {D : Set Space} {ψ : ℝ × Space → ℝ}
    {W : Fin 6 → ℝ → ℝ} {φ : Weight} {f : Cone.Box}
    {U : Spacetime → Transport.Values} {M : Fin 6 → XP → ℝ}
    {m : Fin 6 → Domain → ℝ} {α : Fin 6 → ℝ}

theorem outer_bound (ρ R : ℝ) (n : ∀ x, 0 ≤ ψ x) (z : Domain) :
    Wedge.Remove.mask ρ (outer R ψ) z ≤ ψ (Wedge.Remove.location z) := by
  have y := n (Wedge.Remove.location z)
  apply le_trans (mul_le_of_le_one_left (outer_nonneg R y) (Wedge.Remove.range ρ z.2.2).2)
  exact mul_le_of_le_one_right y (sub_le_self _ (Wedge.Remove.range R z.2.2).1)

theorem mixed_bound (v : Packet.Family r α R) (n : ℕ) {h : ℝ} (l : 0 < h)
    (q : h ≤ Cone.cutoff n) (y : ∀ x, 0 ≤ ψ x) (ρ : ℝ) (i : Fin 6) (z : Domain) :
    v.tests n R h ρ ψ i z ≤ 5/4 * ψ (Wedge.Remove.location z) *
      Multiplier.collisionWeights α n i ‖z.2.2‖ := by
  have g := q.trans (Cone.cutoff_le n)
  have p := (v.weight n l.le g).nonneg i z
  rw [Packet.Family.tests,Wedge.Remove.mask,Pi.mul_apply,← mul_assoc]
  apply (mul_le_mul (outer_bound ρ R y z) (v.sandwich n l.le g i z).2 p (y _)).trans_eq
  ring

variable (a : Tube c r D R K U M m f)
include a

theorem Tube.base (q : Packet.Discrepancy T L C m)
    (pr : 0 < R) (l : L < R) (b : Wedge.Remove.Annular (ψ:=ψ) R ρ (baseTests R ρ ψ)) (p : 0 < ρ)
    (h : ContDiff ℝ ∞ ψ) (k : HasCompactSupport ψ) (n : ∀ x, 0 ≤ ψ x)
    (top : ∀ t ≥ T, ∀ x, ψ (t,x) = 0)
    (off : ∀ t x, ψ (t,x) ≠ 0 → x ∈ D) :
    Packet.Estimate r f D m (fun _ _ => 1) R K 1 ψ (baseTests R ρ ψ) := by
  refine a.estimate c r q b p zero_le_one h.continuous n top off
    (ε:=1) (fun _ => Or.inr rfl) zero_lt_one le_rfl ?_ ?_
  · intro _ z
    rw [one_mul,mul_one]
    exact outer_bound ρ R n z
  intro i
  have d := (q.coefficients (K:=D) l e f i).any_data r i (outer_test pr h k) a.compact
  obtain ⟨_,_,t⟩ := d.quadratic
  exact (t ρ p).1

theorem Tube.mixed (q : Packet.Discrepancy T L C m)
    (v : Packet.Family r α R) (j : ℕ) {γ : ℝ} (pos : 0 < γ) (le : γ ≤ Cone.cutoff j)
    (pr : 0 < R) (l : L < R) (b : Wedge.Remove.Annular (ψ:=ψ) R ρ (v.tests j R γ ρ ψ))
    (p : 0 < ρ) (h : ContDiff ℝ ∞ ψ) (k : HasCompactSupport ψ) (n : ∀ x, 0 ≤ ψ x)
    (top : ∀ t ≥ T, ∀ x, ψ (t,x) = 0)
    (off : ∀ t x, ψ (t,x) ≠ 0 → x ∈ D) :
    Packet.Estimate r f D m (Multiplier.collisionWeights α j) R K (5/4) ψ
      (v.tests j R γ ρ ψ) := by
  refine a.estimate c r q b p (by norm_num) h.continuous n top off
    (ε:=Cone.cutoff j) (Variation.active_weight α j) (Cone.cutoff_pos j)
    (Cone.cutoff_le j) (mixed_bound r v j pos le n ρ) ?_
  intro i
  have d := v.data (i:=i) j (q.coefficients (K:=D) l e f i) (outer_test pr h k) pos le a.compact
  obtain ⟨_,_,t⟩ := d.quadratic
  exact (t ρ p).1

end Rotate

end Discrepancy

end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Pulse
