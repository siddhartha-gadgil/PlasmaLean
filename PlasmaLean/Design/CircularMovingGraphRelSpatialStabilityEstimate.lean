/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialStabilityTotal

/-! # Uniform absolute error estimates on all positive cuts -/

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

variable {η α β' C z : ℝ} {f : Space → ℝ}

theorem Small.restrict (h : Small q x y u δ) (ht : t ∈ Retain.I)
    {Z : Set Space} (sub : Z ⊆ q.E) :
    IntegrableOn (gap v Λ x y u t) Z ∧
    (∫ z in Z, gap v Λ x y u t z) ≤ (SI.light*Λ)^3*δ := by
  obtain ⟨i,j⟩ := h t ht
  exact ⟨i.mono_set sub,(setIntegral_mono_set i (ae_of_all _ gap_nonneg)
    (Eventually.of_forall (fun _ e => sub e))).trans j⟩

theorem nominal_int {Z A : Set Space} {α β : ℝ} (m : MeasurableSet A)
    (f : volume Z ≠ ⊤) : IntegrableOn (nominal A α β) Z := by
  classical
  have d (x : ℝ) : IntegrableOn (fun _ => x) Z := integrableOn_const f
  unfold nominal
  exact Integrable.piecewise m.nullMeasurableSet (Integrable.integrableOn (d _))
    (Integrable.integrableOn (d _))

/-- One pointwise estimate yields a signed error bound simultaneously
on all cuts. It costs no inverse power of the individual cut size. -/
theorem Small.integral (h : Small q x y u δ) (ht : t ∈ Retain.I) (pc : 0 ≤ C)
    {Z : Set Space} (sub : Z ⊆ q.E)
    {w : Space → ℝ} (i : IntegrableOn f Z) (j : IntegrableOn w Z)
    (e : ∀ᵐ z ∂volume.restrict Z, |f z - w z| ≤ C * gap v Λ x y u t z) :
    |(∫ z in Z, f z) - ∫ z in Z, w z| ≤ C * ((SI.light*Λ)^3*δ) := by
  obtain ⟨k,l⟩ := h.restrict ht sub
  rw [← Real.norm_eq_abs,← integral_sub i j]
  have b := norm_integral_le_of_norm_le (k.const_mul C)
    (show ∀ᵐ z ∂volume.restrict Z, ‖f z-w z‖ ≤ C*gap v Λ x y u t z from e)
  rw [integral_const_mul] at b
  exact b.trans (mul_le_mul_of_nonneg_left l pc)

theorem Small.cut (h : Small q x y u δ) (ht : t ∈ Retain.I) (pc : 0 ≤ C)
    (hz : z ∈ Ioc (0:ℝ) 1) (i : IntegrableOn f q.E)
    (e : ∀ z, |f z - nominal (scaledInner v (SI.light*Λ)) α β' z| ≤
      C * gap v Λ x y u t z) :
    |(∫ r in q.Z z, f r) -
      (q.tested.cuts.geometry.core z*α+q.tested.cuts.geometry.shell z*β')| ≤
      C * ((SI.light*Λ)^3*δ) := by
  have m := Ioc_subset_Icc_self hz
  have sub := q.tested.cuts.sub_E m
  rw [← q.tested.cuts.nominal_integral m]
  exact h.integral ht pc sub (i.mono_set sub)
    (nominal_int q.tested.cuts.reg_A.op.measurableSet
      (q.tested.cuts.reg _ m).bd.measure_lt_top.ne) (ae_of_all _ e)

abbrev Survey.ρ (q : Survey v W B d D Λ) :=
  occupied (scaledOuter v (SI.light*Λ)) q.E

theorem Small.power (h : Small q x y u δ) (ht : t ∈ Retain.I) (pc : 0 ≤ C)
    (i : IntegrableOn f q.E)
    (e : ∀ z, |f z - (scaledOuter v (SI.light*Λ)).indicator
      (nominal (scaledInner v (SI.light*Λ)) α β') z| ≤ C * gap v Λ x y u t z) :
    |(∫ r in q.E, f r) -
      (q.tested.cuts.geometry.core q.ρ*α+q.tested.cuts.geometry.shell q.ρ*β')| ≤
      C * ((SI.light*Λ)^3*δ) := by
  have n := q.tested.cuts
  have m := n.reg_O.op.measurableSet
  have a := h.integral ht pc (Subset.refl _) i
    ((nominal_int (α:=α) (β:=β') n.reg_A.op.measurableSet n.reg_E.bd.measure_lt_top.ne).indicator m)
      (ae_of_all _ e)
  rw [setIntegral_indicator m,inter_eq_self_of_subset_right n.sub_O] at a
  rw [← n.nominal_integral n.occupied_cut,show q.Z q.ρ = scaledOuter v (SI.light*Λ) from n.second]
  exact a

end Stability

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
