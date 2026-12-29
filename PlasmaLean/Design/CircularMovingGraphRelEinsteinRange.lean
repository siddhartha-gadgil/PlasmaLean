/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelEinsteinRequired

/-! # A conditional field window for the common fundamental band -/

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
open scoped ContDiff ENNReal


namespace Device

open Bath.Burn.Rel.Einstein Grey

variable {tol : ℝ}

variable {τ b c ε : ℝ} {d : Device τ b}

variable {x : Zone d.a c 1} {y : Zone d.a c 0.9} {P : Parameters}
    {P₀ R N Q L C Λ : ℝ} {s : Sensors} {α : Fin 6 → ℝ}
    {r : MeteredRun d.v d.H x y ε P P₀ R N Q L s (fun i z => α i/z^3) d.W C Λ tol}

variable {B : Set Space} {lo hi E₀ B₀ Z F : ℝ}
    {p : PulsePlan x y (core d.v.R d.v.z) (core d.v.S d.v.w) d.W B lo hi C Λ}
    {o : Observation p.U (Dilation.back (SI.light*Λ) ⁻¹' d.W) 10 ε
      (MeteredRun d.v d.H x y ε P P₀ R N Q L s (fun i z => α i/z^3) d.W C Λ tol)}
    {draw : ℝ≥0}

open Conduction

open Bath
variable {ρ M t χ : ℝ} {G : Space → ℝ}




def TooWide {W : Set Space} {a : Preparation} {u : ℝ} (s : SI.System W)
    (x : Zone a u 1) (V : Set Space) (l h : ℝ) : Prop :=
  ∀ q D X H : ℝ → Space → ℝ, (∀ᵐ z ∂volume.restrict V,
    q 0 z ≤ 0.65 ∧ ContinuousWithinAt (fun t => q t z) (Icc (0:ℝ) 10) 0) →
      ¬ FlatHistory s x V l h q D X H

/-- High-peak exclusion in this model. It allows arbitrary incoming
radiation at positive times and need only hold on the interior. -/
theorem Record.too_wide (rec : d.Record p o draw E₀ B₀ Z F r)
    (env : MagneticEnvelope d ε ρ Λ M G) (he : 0 < ε)
    (target : 20 < magneticUnit ε * (d.l/2))
    (high : 5650^2 ≤ Conduction.peak d ε ρ) :
    TooWide r.system x (axisTube (ρ/2) Λ) (firstMode d ε ρ) (lastMode d ε ρ) := by
  have a : 0 < bottom d ε ρ := lt_of_lt_of_le (by norm_num) env.bounds.1
  have b := env.bounds.2.1
  have g := edges a b
  have big : 5650 ≤ Real.sqrt (Conduction.peak d ε ρ) := Real.le_sqrt_of_sq_le high
  have m : 0.040625 ≤ count d ε ρ :=
    le_trans (b:=2.28e-13*5650^3) (by norm_num)
      (le_trans (by gcongr) (count_bounds a b).1)
  have sub : axisTube (ρ/2) Λ ⊆ axisTube ρ Λ := preimage_mono
    (thickening_mono (half_le_self env.cone.outer.radius.le) _)
  intro q D X H initial law
  have y := rec.launch_floor env sub g.1.le g.2 law
  have : NeBot (ae (volume.restrict (axisTube (ρ/2) Λ))) := by
    apply ae_neBot.mpr
    intro k
    have w := Measure.restrict_apply_univ (μ := volume) (axisTube (ρ/2) Λ)
    rw [k,FunLike.coe_zero,Pi.zero_apply] at w
    exact env.cone.inner.positive.ne w
  obtain ⟨z,hz,⟨l,c⟩,v⟩ :=
    ((ae_restrict_mem env.cone.inner.op.measurableSet).and (initial.and y)).exists
  have f := env.cone.inner.high r he target rec.protected_core.undisturbed 0 (by norm_num) z hz
  have j : 20^2 ≤ G z := by
    rw [env.agrees r rec.protected_core.undisturbed 0 (by norm_num) z (sub hz)]
    exact pow_le_pow_left₀ (by norm_num) f.le 2
  have w : 16*count d ε ρ < q 0 z := v c j
  linarith only [m,w,l]

/-- Sufficient and necessary tests on the same envelope. The gap
between the two field thresholds is left open. The sufficient test
is conditional on an upper bound on the physical field. -/
theorem Record.field_window (rec : d.Record p o draw E₀ B₀ Z F r)
    (env : MagneticEnvelope d ε ρ Λ M G)
    (a : SlowlyVarying ρ Λ (fun z => min (G z) (Conduction.peak d ε ρ)))
    (he : 0 < ε) :
    (Conduction.peak d ε ρ ≤ 5000^2 →
      d.LocalBudget r ρ (Brightness.transfer x.control (count d ε ρ) env.trimmed.continuous)
        p (o.history r)) ∧
    (20 < magneticUnit ε * (d.l/2) → 5650^2 ≤ Conduction.peak d ε ρ →
      TooWide r.system x (axisTube (ρ/2) Λ) (firstMode d ε ρ) (lastMode d ε ρ)) := by
  refine ⟨fun cap => rec.local_budget env a ?_,rec.too_wide env he⟩
  exact Brightness.moderate (lt_of_lt_of_le (by norm_num) env.bounds.1)
    env.bounds.2.1 cap


end Device
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
