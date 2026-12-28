/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelStressObstructionRow

/-! # A bounded directional momentum law for every charged population -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
open Bath.Burn Bath.Burn.Rel Rel.Mild CoilControl
open Rel.Kernel.Local.Reaction (Parameters)
open Rel.Transfer (Sensors)
open Fields MeasureTheory Set Filter Topology Metric Flight Flight.Species
open Pulse Cuts PhaseData
open Burn.Operating hiding I Layer SpatialLedger SpatialErrors

open Rel.Kernel Rel.Kernel.Local.Reaction Spatial
open scoped RealInnerProductSpace ContDiff NNReal ENNReal

namespace StressObstruction

variable {tol : ℝ}

variable {K : Set Space} {l : ℝ} {j : Jet K 0} {A₀ B₀ D₀ E₀ : AnglePoint → Space}
    {a : Rel.Kernel.Preparation} {c ε : ℝ} {H : Space → Space}
    {v : TraceVacuum l j A₀ B₀ D₀ E₀} {x : Rel.Kernel.Zone a c 1} {y : Rel.Kernel.Zone a c 0.9}
    {P : Parameters} {P₀ R N Q L C Λ : ℝ} {s : Sensors}
    {rate : Fin 6 → ℝ → ℝ} {W : Set Space}

open MaxwellGroup Column MeteredRun

variable (r : MeteredRun v H x y ε P P₀ R N Q L s rate W C Λ tol)

/-- One species balance, including fast helium. The source combines the
Lorentz, singular angular and reaction terms of the actual kinetic law. -/
theorem species_balance (mh : Measurable H) (he : 0 < ε)
    (sg : ∀ D, Sample.Singular D rate) (X : Space) (i : Fin 6) :
    ∃ M ρ S J, Balance (Dilation.back (SI.light*Λ) ⁻¹' W) 10 M ρ S J ∧
      ∀ t z Y, ⟪Y,J t z⟫ = (10^20 * SI.light) *
        component i (r.cells t (Spatial.back z)) X Y := by
  have pm : 0 ≤ P.A+10*N := by
    have b := r.traces.box 0 0
    obtain ⟨p,hp⟩ := b.exists
    exact hp.1.trans hp.2
  obtain ⟨K,⟨d⟩⟩ := observed r mh he
  obtain ⟨N',D,_,_,pd,m⟩ := Spatial.profiles a.p P L pm
  obtain ⟨f⟩ := m r.traces
  let u := (normalized d f pd (sg D) (chargeUnit ε) i).si _
    ((linked d f pd (sg D) r.traces i).equation (G := (r.run.run 0).w) r.traces.trace)
  obtain ⟨M,h⟩ := u.balance (h:=innerSL ℝ X) (innerSL ℝ X).contDiff
  exact ⟨M,_,_,_,h,fun t z Y => row u (f.phase i t (Spatial.back z)).units rfl X Y⟩

/-- All five charged species on the same run, projected along X.
The proportionality constant is strictly positive and independent of the run. -/
theorem momentum_balance (op : IsOpen W) (mh : Measurable H) (he : 0 < ε)
    (sg : ∀ D, Sample.Singular D rate) (X : Space) :
    ∃ M ρ S J κ, Balance (Dilation.back (SI.light*Λ) ⁻¹' W) 10 M ρ S J ∧
      0 < κ ∧ ∀ t z Y, ⟪Y,J t z⟫ = κ * r.stressSI t X Y z := by
  have mw := (op.preimage (show Continuous (Dilation.back (SI.light*Λ)) by
    unfold Dilation.back; fun_prop)).measurableSet
  choose m ρ f j b q using species_balance r mh he sg X
  have a := ((((b 0).add mw (b 1)).add mw (b 3)).add mw (b 2)).add mw (b 4)
  have p : 0 < pressureUnit := by unfold pressureUnit Fusion.keV; positivity
  refine ⟨_,_,_,_,(10^20 * SI.light)/pressureUnit,a,div_pos (mul_pos
    (by norm_num) light_pos) p,?_⟩
  intro t z Y
  simp only [Pi.add_apply,inner_add_right,q,stressSI,charged,← mul_assoc,
    div_mul_cancel₀ _ p.ne']
  ring

end StressObstruction
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
