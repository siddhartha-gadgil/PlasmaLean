/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialStabilityCenterMean

/-! # Recovering every time trace on every interior unit ball -/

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


theorem Bounded.resolved (j : Bounded r Y b 1 J)
    (ref : ReferenceCell a s P 10 L Y V') (pm : 0 ≤ P.A+10*N) (ch : Continuous H)
    (sg : Sample.Singular L rate) (tr : Traced r u) :
    Resolved r u Y V' (ball b 1) J := by
  obtain ⟨_,_,h⟩ := phase_cap ref N (e:=e) (x:=x) (y:=y) (v:=v) (H:=H)
  have z : Squared r Y (ball b 1) J := by
    refine ⟨fun t ht => (local_norm b 1 _).symm.le.trans (j.field t ht),?_⟩
    filter_upwards [j.phase] with t ht i
    have m := h r i t
    exact ⟨(bounded_integral measure_ball_lt_top.ne m.1 (phase_error_nonneg i t) m.2).1,ht i⟩
  exact z.resolved ref measurableSet_ball measure_ball_lt_top.ne pm ch sg tr

theorem center_volume {r : ℝ} (p : 0 < r) : 0 < volume.real (ball (0:Space) r) := by
  apply ENNReal.toReal_pos _ measure_ball_lt_top.ne
  exact (isOpen_ball.measure_pos volume ⟨0,mem_ball_self p⟩).ne'

/-- First pick an arbitrarily small target mean discrepancy on
the unit balls. The radius obtained is independent of vessel size. -/
theorem unit_radius (L J : ℝ) (p : 0 < δ) :
    ∃ σ : ℝ, 0 < σ ∧ ∀ {tol : ℝ} {b : Space} {t : ℝ}
      {u : ℝ → Space → Cell} {V' : ℝ → Cell},
      tol ∈ Icc (0:ℝ) σ → StronglyMeasurable (u t) →
      CellsClose u V' (ball b 1) t (Species.μ.real (allSlots L)*(6*(J*tol^2))) →
      (∫ z in ball b 1, ‖u t z - V' t‖) ≤ δ * volume.real (ball (0:Space) 1) := by
  let K := Species.μ.real (allSlots L)*6*J / volume.real (ball (0:Space) 1)
  obtain ⟨σ,pσ,k⟩ := relative_radius K p
  refine ⟨σ,pσ,?_⟩
  intro tol b t u V' j m h
  have a : CellsClose u V' (ball b 1) t (K*volume.real (ball b 1)*tol^2 + 0*1^2) := by
    rw [Measure.addHaar_real_ball_center,zero_mul,add_zero]
    unfold K
    rw [div_mul_cancel₀ _ (center_volume zero_lt_one).ne']
    convert h using 1
    ring
  simpa only [Measure.addHaar_real_ball_center,zero_div,zero_mul,add_zero] using
    a.young p measure_ball_lt_top.ne m (k tol j)

end Stability

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
