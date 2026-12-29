/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelDiagnosticBandCompare

/-! # A single intermediate band gives a background-free null test -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
open Bath.Burn Bath.Burn.Rel Rel.Mild CoilControl
open Rel.Kernel.Local.Reaction (Parameters)
open Rel.Transfer (Sensors)
open Fields MeasureTheory Set Filter Topology Metric Flight Flight.Species
open Pulse Cuts PhaseData
open Burn.Operating hiding I Layer SpatialLedger SpatialErrors
open Spatial Stress Forms Contract Design.RationalStellarator PolynomialField
open Rel.Kernel Vacuum Bath.Burn.Retain MeteredRun
open scoped NNReal RealInnerProductSpace
open MaxwellGroup Column

open scoped ContDiff ENNReal
namespace Dilute

open Rel.Transfer Rel.Kernel.Local Rel.Kernel.Local.Reaction
open PlasmaLean.Circular.Construction.Flow.Persist.Burn
open Real

namespace Diagnostic

open ReactionLaw PlasmaLean.Contract

namespace BandPass

variable {τ b c a ρ H h δ e Bmax η minD Z F t : ℝ} {d : Device τ b}
    {x : Zone d.a c 1} {y : Zone d.a c 0.9} {α : Fin 6 → ℝ} {draw : ℝ≥0}
    {w : Sample d x y a α draw} {D : Set Space}



def box (E : ℝ → ℝ) (e : ℝ) : ℝ := if E e ∈ Ioc (500:ℝ) 1500 then 1 else 0

theorem hard {E : ℝ → ℝ} (m : Measurable E) (p : ∀ e, |E e-e| ≤ 200) :
    Leakage 0 (box E ∘ shellK Collision.A) ∧ Throughput 700 1100 1 (box E) := by
  refine ⟨exact_leakage (E:=E ∘ shellK Collision.A) (m.comp (kinetic_meas _)) (fun _ => p _),
    Measurable.ite (m measurableSet_Ioc) measurable_const measurable_const,?_,one_pos,?_⟩
  · intro e
    unfold box
    split <;> simp
  intro e he
  have b : E e ∈ Ioc (500:ℝ) 1500 := by
    obtain ⟨a,b⟩ := abs_le.mp (p e)
    constructor <;> linarith only [a,b,he.1,he.2]
  simp [box,b]

/-- One energy band on the same volume with the same birth spectrum.
No upper bound on multiplicative uncertainty is needed for a null
comparison in the absence of any additive background. -/
theorem single_band (s : Whole w ρ H h δ e Bmax η minD Z F)
    (m : MeasurableSet D) (sub : D ⊆ shielded d w.Λ (a^2)) (pos : 0 < volume.real D)
    {σ j : ℝ} (p : 0 < σ) (cj : j ∈ Icc 300 700)
    (u : t/a^2 ∈ Icc (1.10*σ) 10)
    {E : ℝ → ℝ} (a₀ : Measurable E) (a₁ : ∀ e, |E e-e| ≤ 200) :
    let k := a^2
    let f := ReactionLaw.distribution k w.run.cells t
    let S := ∫ z in D, production k d.a.p w.P (f z)
    (∫ z in D, detected (box E ∘ shellK Collision.A) (f z)) = 0 ∧ 0 < S ∧
      k * (σ * 0.13) * S < ∫ z in D, detector d x y w.Λ k t σ j (box E) z := by
  intro k f S
  have pk : 0 < k := pow_pos s.exterior.protected_pulse.scale 2
  have ht : t ∈ Icc 0 (k*10) :=
    ⟨(mul_pos (mul_pos (by norm_num) p) pk).le.trans ((le_div_iff₀ pk).mp u.1),
      ((div_le_iff₀ pk).mp u.2).trans_eq (mul_comm _ _)⟩
  obtain ⟨r,j⟩ := hard a₀ a₁
  have n := conversion w.run pk w.hc w.hq ht m sub pos le_rfl r
  have g := lower j s m sub pos p cj u
  rw [one_mul] at g
  refine ⟨le_antisymm ?_ n.1,(observe w.run pk w.hc w.hq ht m sub pos).2.pos,g⟩
  simpa only [mul_zero,zero_mul] using n.2

end BandPass

end Diagnostic

end Dilute
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
