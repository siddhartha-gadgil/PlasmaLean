/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelEinsteinArbitrary

/-! # A cubic startup obstruction for non-flat similarity spectra -/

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




open Similarity
variable {V : Set Space} {q D X H : ℝ → Space → ℝ} {S : ℝ → Measure ℝ} {θ : ℝ → ℝ}

private theorem cubic (c : Rel.Control) {g K q : ℝ}
    (p : 20^2 ≤ g)
    (u : Gyro.gross c 0 * g - K / Real.sqrt g * q ≤ 1+c.C 0) :
    6.8*(Real.sqrt g)^3 < K*q := by
  have l : 0 < g := lt_of_lt_of_le (by norm_num) p
  have n : 0 < Real.sqrt g := Real.sqrt_pos.mpr l
  have m : 6.9 ≤ Gyro.gross c 0 := by
    rw [Gyro.gross_eq c (show (0:ℝ) ∈ Icc 0 10 by norm_num)]
    exact Gyro.launch c
  have j : 6.8*g < K / Real.sqrt g * q := by
    linarith only [p,u,Gyro.cooling_launch c,mul_le_mul_of_nonneg_right m l.le]
  rw [div_mul_eq_mul_div,lt_div_iff₀ n] at j
  rw [pow_succ,Real.sq_sqrt l.le]
  linarith only [j]

/-- No lower bound on the bandwidth, linewidth, or on the shape
of the incident spectrum is used. A high-field limit with bounded
initial stock requires efficiency to grow at least cubically. -/
theorem Record.cubic_stock (rec : d.Record p o draw E₀ B₀ Z F r)
    (env : MagneticEnvelope d ε ρ Λ M G) (sub : V ⊆ axisTube ρ Λ)
    (shape : Template x.control.p S θ) (law : SpectralHistory r.system x V S θ q D X H) :
    ∀ᵐ z ∂volume.restrict V,
      ContinuousWithinAt (fun s => q s z) (Icc (0:ℝ) 10) 0 → 20^2 ≤ G z →
        6.8*(Real.sqrt (G z))^3 < efficiency x.control S θ 0 * q 0 z := by
  filter_upwards [rec.nonflat_launch env sub shape law] with z hz b a
  exact cubic x.control a (hz b)

private theorem efficiency_floor {g K q : ℝ}
    (p : 2.5e15 < Real.sqrt g)
    (a : q ∈ Icc (0:ℝ) 0.65)
    (u : 6.8*(Real.sqrt g)^3 < K*q) : 1.6e47 < K := by
  have i := pow_le_pow_left₀ (by norm_num) p.le 3
  by_contra! j
  linarith only [i,u,mul_le_mul j a.2 a.1 (by norm_num)]

theorem Record.extreme_efficiency (rec : d.Record p o draw E₀ B₀ Z F r)
    (env : MagneticEnvelope d ε ρ Λ M G) (he : 0 < ε)
    (target : 2.5e15 < magneticUnit ε * (d.l/2))
    (shape : Template x.control.p S θ)
    (init : ∀ᵐ z ∂volume.restrict (axisTube (ρ/2) Λ),
      q 0 z ∈ Icc (0:ℝ) 0.65 ∧ ContinuousWithinAt (fun s => q s z) (Icc (0:ℝ) 10) 0)
    (law : SpectralHistory r.system x (axisTube (ρ/2) Λ) S θ q D X H) :
    1.6e47 < efficiency x.control S θ 0 := by
  have : NeBot (ae (volume.restrict (axisTube (ρ/2) Λ))) := by
    apply ae_neBot.mpr
    intro k
    have w := Measure.restrict_apply_univ (μ := volume) (axisTube (ρ/2) Λ)
    rw [k,FunLike.coe_zero,Pi.zero_apply] at w
    exact env.cone.inner.positive.ne w
  have u := rec.cubic_stock env env.interior_sub shape law
  obtain ⟨z,hz,⟨b,j⟩,k⟩ :=
    ((ae_restrict_mem env.cone.inner.op.measurableSet).and (init.and u)).exists
  have f := env.cone.inner.high r he target rec.protected_core.undisturbed 0 (by norm_num) z hz
  have l : 2.5e15 < Real.sqrt (G z) := by
    rw [env.agrees r rec.protected_core.undisturbed 0 (by norm_num) z (env.interior_sub hz),
      Real.sqrt_sq (norm_nonneg _)]
    exact f
  have g := (Real.lt_sqrt (by norm_num : (0:ℝ) ≤ 2.5e15)).mp l
  exact efficiency_floor l b (k j (le_trans (by norm_num) g.le))


end Device
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
