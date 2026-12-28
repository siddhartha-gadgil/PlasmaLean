/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialStabilitySurvey
public import PlasmaLean.Design.CircularMovingGraphRelSpatialPhotonCostLab

/-! # Startup and thermal launch measured on the physical enclosing cut -/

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

open Cuts PhaseData Contract Rel.Transfer PhotonCost
variable {B : Set Space} {ε D F : ℝ} {σ : SI.System (Dilation.back (SI.light*Λ) ⁻¹' W)}
    {r' : CompleteRun v H x y (Spatial.chargeUnit ε) 10 pt P P₀ R N Q L s rate Λ tol}
    {q : Survey v W B d D Λ} {electric : ℝ → ℝ → ℝ} {l' : PulseHistory 10}

theorem scale_integral (f : Space → ℝ) :
    (∫ z : Space, f (SI.light⁻¹ • z)) = SI.light^3 * ∫ z, f z := by
  rw [Measure.integral_comp_inv_smul_of_nonneg volume f Spatial.light_pos.le,smul_eq_mul]
  simp [Space]

theorem physical_launch (tr : Traced r' u) (q : Survey v W B d D Λ)
    {f : Cell → ℝ} (z : f 0 = 0) :
    (∫ x in q.E, f (Operation.restore u 0 x)) = SI.light^3 * ∫ x, f (u 0 x) := by
  have p : QuasiMeasurePreserving (Dilation.back SI.light) volume volume :=
    Measure.quasiMeasurePreserving_smul volume (inv_ne_zero Spatial.light_pos.ne')
  have sub : Dilation.back SI.light ⁻¹' scaledOuter v Λ ⊆ q.E := by
    unfold scaledOuter
    rw [CompleteRun.scale_preimage]
    exact q.tested.cuts.sub_O
  rw [← scale_integral (fun z => f (u 0 z))]
  apply setIntegral_eq_integral_of_ae_compl_eq_zero
  filter_upwards [p.ae (compared tr)] with y k m
  have a : Operation.restore u 0 y = 0 := k.2.2 (fun j => m (sub j))
  exact (congrArg f a).trans z

/-- The denominator and laboratory thermal stock have precisely the
same physical normalization, even in the perturbed interior. -/
theorem start_joules (pl : 0 < Λ) (tr : Traced r' u)
    (th : Spatial.Thermal σ a.p P u)
    (h : Observed q.tested.cuts (σ.signals (Operation.powers a.p P u)) σ.meter q.k
      (SI.light*Λ) tol electric l') :
    (l'.startupAbsorbed : ℝ) = (Distributed.jouleUnit*Λ^3)*(50*electrons u Λ) ∧
    mass q.E σ.lab 0 = (Distributed.jouleUnit*Λ^3)*heat u Λ := by
  constructor
  · have m := h.recorded.particles 1 Retain.full_cut 0 (by constructor <;> norm_num) .electron
    rw [q.tested.cuts.last] at m
    rw [h.ledger.startup,m]
    have j (x : Space) : (σ.signals (Operation.powers a.p P u)).count .electron 0 x =
        10^20*rawCount (Operation.restore u 0 x) 2 := Operation.number th _ _ _
    have zero : rawCount 0 2 = 0 := by
      rw [rawCount]
      exact integral_eq_zero_of_ae (species_ae (Lp.coeFn_zero ℝ 1 Species.μ) _)
    simp_rw [mass,j,integral_const_mul,physical_launch tr q (f:=fun z => rawCount z 2) zero]
    unfold electrons Distributed.jouleUnit Spatial.pressureUnit
    field_simp
  simp_rw [mass,measured_lab th,integral_const_mul,physical_launch tr q cellHeat_zero]
  unfold heat Distributed.jouleUnit Spatial.pressureUnit
  field_simp

end Stability

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
