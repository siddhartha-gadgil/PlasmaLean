/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelDiscrepancyRetardedCropped
public import PlasmaLean.Design.CircularMovingGraphRelProductLimitFieldReplace
public import PlasmaLean.Design.CircularMovingGraphRelProductLimitParticles
public import PlasmaLean.Design.CircularMovingGraphRelColumnTensorSource
public import PlasmaLean.Design.CircularMovingGraphRelDiscrepancyDynamics

/-! # Cylindrical tensor tests of a physical blow-up -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Pulse.Discrepancy.Rays
open Fields MeasureTheory Set Filter Topology Real Metric Planar
open MaxwellGroup Flight Flight.Species RelJump MaxwellGroup.Kirchhoff Retarded
open Average (Spacetime)
open scoped ENNReal ContDiff RealInnerProductSpace

namespace Lab
open Column Rel.Kernel Rel.Kernel.Local.Reaction Rel.Transfer Sample Transport

variable {S T t L C R e r : ℝ} {g Q : SpaceSlots} {τ : ℕ → ℝ} {f : ℕ → ℝ → Total}
    {a : ℕ → Space} {s : Sensors} {P : Parameters} {F : Fin 6 → ℕ → Spacetime → Space → ℝ}
    {z : ℕ → ℕ} {d : Calibrated} {D : Set Space} {b : Space}
    {rate : Fin 6 → ℝ → ℝ} {U : Spacetime → Values} {ψ : ℝ × Space → ℝ}
    {j : Species.Momentum → ℝ} {χ : Space → ℝ} {init : Space → Cell}
    {H : Space → Space} {Y : Space → MaxwellGroup.Fiber} {G : Species.Phase → ℝ}
    {V : MaxwellGroup.State} {J : ℝ → MaxwellGroup.State}

structure Localized (t : ℝ) (D : Set Space) (χ : Space → ℝ)
    (j : Species.Momentum → ℝ) (ψ : ℝ × Space → ℝ) : Prop where
  probe : Kinetic.Probe j
  smooth : ContDiff ℝ 2 ψ
  compact : HasCompactSupport ψ
  terminal : ∀ x, ψ (t,x) = 0
  support : ∀ v, v.1 ∈ Icc 0 t → ψ v ≠ 0 → v.2 ∈ D ∩ Function.support χ

theorem cropped_cells (L : ℝ) (h : ∀ i, LimitBox C (g i)) (x : Spacetime) :
    cellsOf L (cropped L g) x = cellsOf L g x := by
  apply Lp.ext
  apply all_species_ae
  intro i
  filter_upwards [cropped_slot (cropped_limit L h) L x i,cropped_slot h L x i] with v u b
  rw [u,b]
  by_cases h : v ∈ closedBall (0:Space) L <;> simp [cropped,h]

variable (l : Localized t D χ j ψ)
include l

theorem Localized.valid : Test (Column.tensor ψ j) :=
  tensor_test l.probe l.smooth.continuous l.compact

theorem Localized.diff (i : Fin 6) : ContDiff ℝ 2 (Column.tensor ψ j i) :=
  tensor_smooth l.probe (by simp) l.smooth i

theorem Localized.zero (c : IsCompact D) {y : Spacetime}
    (u : y.fst ∈ Ioo 0 t) (v : y.snd ∉ D) (i : Fin 6) (p : Space) :
    (y.fst,y.snd,p) ∉ tsupport (Column.tensor ψ j i) := by
  have s : (y.fst,y.snd) ∉ tsupport ψ := by
    rw [notMem_tsupport_iff_eventuallyEq]
    filter_upwards [continuous_fst.continuousAt.eventually (Icc_mem_nhds u.1 u.2),
      continuous_snd.continuousAt.eventually (c.isClosed.isOpen_compl.mem_nhds v)] with a w h
    exact Classical.byContradiction fun d => h (l.support a w d).1
  have a : Continuous (fun z : ℝ × Point => (z.1,z.2.1)) := by fun_prop
  apply notMem_tsupport_iff_eventuallyEq.mpr
  filter_upwards [(a.tendsto (y.fst,y.snd,p)).eventually
    (notMem_tsupport_iff_eventuallyEq.mp s)] with z m
  simp [Column.tensor,m]

theorem Localized.initial (p : 0 ≤ t)
    (loc : ∀ r, MemLp G 2 (Species.ν.restrict (ball 0 r ×ˢ univ)))
    (eq : ∀ᵐ x, x ∈ D ∩ Function.support χ → ∀ᵐ v ∂Species.μ, G (x,v) = init x v) :
    initialMoment (Column.tensor ψ j) G = ∫ x, integralTest j (init x) * ψ (0,x) := by
  unfold initialMoment
  rw [integral_prod _ (initial_integrable l.valid loc)]
  apply integral_congr_ae
  filter_upwards [eq] with x h
  by_cases a : ψ (0,x) = 0
  · simp [Pulse.eval,Column.tensor,a]
  rw [integralTest,← integral_mul_const]
  apply integral_congr_ae
  filter_upwards [h (l.support _ (left_mem_Icc.mpr p) a)] with y e
  change G (x,y) * (ψ (0,x)*j y) = _
  rw [e]
  ring

end Lab

end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Pulse.Discrepancy.Rays
