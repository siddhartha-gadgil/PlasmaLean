/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelGlobalEnergyBalance
public import PlasmaLean.Design.CircularMovingGraphRelGlobalEnergyHistory

/-! # Energy accounting on the occupied phase cylinder -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Pulse
open Fields MeasureTheory Set Filter Topology Metric MaxwellGroup Flight Flight.Species RelJump
open scoped NNReal RealInnerProductSpace ContDiff

open Average (Spacetime BoundedBox Channel)
open GraphMetric GraphMetric.LaunchCap CoilControl

open Rel.Transfer (Sensors)
open Rel.Kernel.Local.Reaction

open PlasmaLean.Circular.Construction.Flow.Persist.Burn
open Sample


variable {L C : ℝ} {s : Sensors} {P : Parameters} {b : Calibrated}
    {F : Fin 6 → ℕ → Spacetime → Space → ℝ} {z : ℕ → ℕ}
    {g : Fin 6 → Spacetime → Space → ℝ}
    {q : Fin 6 → ℝ} {τ M N Q δ : ℕ → ℝ}
    {src : ∀ n, Source q (τ n) (P.loss + Sensors.shift P) (M n) (N n) (Q n)
      (combined P (s.theta b) (s.gain b P))}
    {rate : Fin 6 → ℝ → ℝ} {hr : ∀ i, Measurable (rate i)}
    {k : ℕ → MaxwellGroup.Kernel} {p : ∀ n, 0 ≤ τ n} {D : ℕ → Flight.Field}
    {x : ℕ → Total} {Y : ℕ → MaxwellGroup.State}
    {u : ∀ n, History (τ n)} {f : ℕ → ℝ → Total} {T R : ℝ} {h : ℕ → ℝ}
    {J : ℝ → MaxwellGroup.State}

variable {R : ℝ} {H : Space → Space} {x₀ : Total} {V : MaxwellGroup.State}
    (w : Sample τ f T L C (fun _ => 0) s P F z g)
    (d : GlobalDynamics s b P masses q rate T L R g x₀ V H J)
include d

theorem GlobalDynamics.cooling_nonneg :
    ∀ᵐ t ∂volume.restrict (Ioc 0 T), 0 ≤ totalCooling s b P L g t := by
  have m : MeasurableSet (slab T) :=
    measurableSet_Ioo.preimage (WithLp.continuous_fst _ _ _).measurable
  have a : ∀ᵐ t ∂volume, t ≠ T := by simp [ae_iff]
  filter_upwards [patch_ae m d.dynamics.stopped T,ae_restrict_mem measurableSet_Ioc,
    ae_restrict_of_ae a] with t j v nt
  apply integral_nonneg_of_ae
  filter_upwards [j] with x h
  have g₀ := (h (show t ∈ Ioo 0 T from ⟨v.1,lt_of_le_of_ne v.2 nt⟩)).box
  let y := Transport.stateAt L g t x
  change Box s.v.M y at g₀
  change 0 ≤ s.v.physicalGate b y * s.removed b P y
  rw [← show (s.theta b).value t y = _ from s.v.physicalGate_eq b t g₀]
  by_cases n : (s.theta b).value t y = 0
  · simp [n]
  rw [← s.removed_eq b P g₀ n]
  exact mul_nonneg ((s.theta b).bound _ _).1 ((s.coldPower b P).bound _ _).1

include w in
theorem Sample.cooling_full (pt : 0 ≤ T) :
    IntervalIntegrable (totalCooling s b P L g) volume 0 T := by
  let K : Set Spacetime := slab T ∩ {x | x.snd ∈ closedBall 0 R}
  have mk : MeasurableSet K := (measurableSet_Ioo.preimage
    (WithLp.continuous_fst _ _ _).measurable).inter
    (measurableSet_closedBall.preimage (WithLp.continuous_snd _ _ _).measurable)
  have fk : volume K < ⊤ := by
    have e : K ⊆ WithLp.toLp 2 '' (Icc (0:ℝ) T ×ˢ closedBall (0:Space) R) :=
      fun x h => ⟨(x.fst,x.snd),⟨Ioo_subset_Icc_self h.1,h.2⟩,rfl⟩
    exact (measure_mono e).trans_lt
      ((isCompact_Icc.prod (isCompact_closedBall _ _)).image
        (WithLp.prodContinuousLinearEquiv 2 ℝ ℝ Space).symm.continuous).measure_lt_top
  have : IsFiniteMeasure (volume.restrict K) := ⟨by simpa using fk⟩
  have i := (w.regional.subset (show K ⊆ slab T from inter_subset_left)).removed b
  let G := fun t x => localLoss s b P (Transport.stateAt L g t x)
  have j := patch_integral (g := G) pt mk (show K ⊆ slab T from inter_subset_left)
    i.limit (.of_forall fun _ => .of_forall fun _ => rfl)
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le pt]
  refine ((intervalIntegrable_iff_integrableOn_Ioc_of_le pt).mp j.2.1).congr_fun_ae ?_
  have nt : ∀ᵐ t ∂volume, t ≠ T := by simp [ae_iff]
  filter_upwards [ae_restrict_mem measurableSet_Ioc,ae_restrict_of_ae nt,d.support] with t h n o
  apply integral_congr_ae
  filter_upwards [o] with x e
  by_cases hx : x ∈ closedBall (0:Space) R
  · exact indicator_of_mem (show WithLp.toLp 2 (t,x) ∈ K from
      ⟨⟨h.1,lt_of_le_of_ne h.2 n⟩,hx⟩) _
  rw [Rel.Kernel.Local.Reaction.patch,indicator_of_notMem
    (show WithLp.toLp 2 (t,x) ∉ K from fun v => hx v.2)]
  simp only [Transport.stateAt,e hx,vacuum_loss]

include w in
theorem GlobalEnergy.representative (j : GlobalEnergy s b P T L g x₀ V J) (pt : 0 ≤ T) :
    ∃ E : ℝ → ℝ, ContinuousOn E (Icc 0 T) ∧
      E =ᵐ[volume.restrict (Ioc 0 T)] phaseMoment L g (energy masses) ∧
      E 0 = moment (energy masses) 0 x₀ ∧
      ∀ t ∈ Icc 0 T, ‖forced V (fun r => -J r) t‖^2/2 + E t +
        (∫ r in (0:ℝ)..t, totalCooling s b P L g r) = ‖V‖^2/2 + moment (energy masses) 0 x₀ := by
  let H₀ := ‖V‖^2/2 + moment (energy masses) 0 x₀
  let E := fun t => H₀ - ‖forced V (fun r => -J r) t‖^2/2 -
    (∫ r in (0:ℝ)..t, totalCooling s b P L g r)
  have a := intervalIntegral.continuousOn_primitive_interval'
    (w.cooling_full d pt) left_mem_uIcc
  rw [uIcc_of_le pt] at a
  refine ⟨E,(continuousOn_const.sub
    ((d.continuous.norm.pow 2).div_const 2).continuousOn).sub a,?_,?_,?_⟩
  · filter_upwards [j.balance] with t h
    unfold E H₀
    linarith
  · simp [E,H₀,MaxwellGroup.initial]
  intro t _
  unfold E H₀
  ring

end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Pulse
