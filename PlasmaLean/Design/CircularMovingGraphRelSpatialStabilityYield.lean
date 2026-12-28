/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialStabilityCount

/-! # Cumulative event yield at every prefix of the pulse -/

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

/-- Coefficient for the activated event rate, including all six
momentum slots. It does not depend on device size. -/
def eventFactor (s : Sensors) (b : Calibrated) (P : Parameters) (L : ℝ) :=
  (cost s b P 1:ℝ)^2 * (Species.μ.real (allSlots L) * 6)

theorem eventFactor_nonneg (s : Sensors) (b : Calibrated) (P : Parameters) (L : ℝ) :
    0 ≤ eventFactor s b P L :=
  mul_nonneg (sq_nonneg _) (mul_nonneg ENNReal.toReal_nonneg (by norm_num))

/-- All released events are counted with the activation from the
actual species mix. The target is the exact homogeneous inventory at
each prefix. -/
theorem yield_error {n : ℝ} {z : Rel.Kernel.Zone a c n} {p : Inventory z}
    (cfg : Settings s P M P' L c) (h : p.Cover M P') (size : P.A+10*N ≤ s.v.M)
    (pm : 0 ≤ P.A+10*N) {D : Set Space} (fd : volume D ≠ ⊤)
    {B : ℝ} (est : Resolved r u p.profile p.cell D B) (tr : Traced r u)
    (t : ℝ) (ht : t ∈ Icc 0 10) :
    |burn a.p P u D t - volume.real D * (n * z.s.burn t)| ≤
      Real.sqrt (volume.real D * (eventFactor s a.p P L * B)) * t := by
  obtain ⟨i,k⟩ := count_int (b:=a.p) (Operation.cells_of_traces pm tr) fd ht
  let R := (Rel.Kernel.rates z.fit a.ht z.d).rate
  have j : IntervalIntegrable R volume 0 t :=
    ContinuousOn.intervalIntegrable_of_Icc ht.1
      ((Rel.Kernel.rates z.fit a.ht z.d).cR.mono (Icc_subset_Icc_right ht.2))
  let g := fun w => volume.real D * (n * R w)
  have l : (∫ w in (0:ℝ)..t, g w) = volume.real D * (n * z.s.burn t) := by
    unfold g
    rw [intervalIntegral.integral_const_mul,intervalIntegral.integral_const_mul,z.s.events ht]
  have v : IntervalIntegrable g volume 0 t := (j.const_mul n).const_mul _
  rw [burn,← l,← intervalIntegral.integral_sub i v,← Real.norm_eq_abs]
  refine (intervalIntegral.norm_integral_le_of_norm_le_const
    (C:=Real.sqrt (volume.real D * (eventFactor s a.p P L * B))) ?_).trans_eq ?_
  · intro w hw
    rw [uIoc_of_le ht.1] at hw
    have he := events cfg h size est tr w ⟨hw.1.le,hw.2.trans ht.2⟩
    have q := he.total fd
    rw [integral_sub (k w) (integrableOn_const fd),setIntegral_const,smul_eq_mul] at q
    unfold eventFactor
    rw [mul_assoc ((cost s a.p P 1:ℝ)^2),mul_assoc (Species.μ.real _)]
    exact q
  rw [sub_zero,abs_of_nonneg ht.1]

end Stability

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
