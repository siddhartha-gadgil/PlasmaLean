/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelEinsteinUniform

/-! # Uniform cubic obstruction for non-flat, time-dependent spectra -/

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




open Similarity Radial Doppler
variable {V : Set Space} {q D X H : ℝ → Space → ℝ} {W A : ℝ}

private theorem cubic_price {K g L : ℝ}
    (strong : 20^2 ≤ g) (w : Real.sqrt g * L ≤ K)
    {v : ℝ} (b : v*g < L) : v*(Real.sqrt g)^3 < K := by
  have p : 0 < g := lt_of_lt_of_le (by norm_num) strong
  have j := mul_lt_mul_of_pos_left b (Real.sqrt_pos.mpr p)
  rw [pow_succ,Real.sq_sqrt p.le]
  linarith only [j,w]

theorem Record.uniform_cubic (rec : d.Record p o draw E₀ B₀ Z F r)
    (env : MagneticEnvelope d ε ρ Λ M G) (sub : V ⊆ axisTube ρ Λ)
    (g : Gradient d.a.p A) (law : AngularHistory r.system x V W q D X H) :
    ∀ᵐ t ∂volume.restrict (Ioo (0:ℝ) 10), ∀ᵐ z ∂volume.restrict V,
      20^2 ≤ G z → 4.3 * (Real.sqrt (G z))^3 < 8.4e22 * A * W * q t z := by
  filter_upwards [rec.uniform_price env sub g law,ae_restrict_mem measurableSet_Ioo] with t v ht
  filter_upwards [v] with z w j
  have h := Ioo_subset_Icc_self ht
  apply cubic_price j w
  have u := mul_le_mul_of_nonneg_right (Gyro.gross_bounds x.control h).1
    (le_trans (by norm_num) j)
  linarith only [u,j,cooling_ceiling x.control h]

theorem Record.uniform_launch (rec : d.Record p o draw E₀ B₀ Z F r)
    (env : MagneticEnvelope d ε ρ Λ M G) (sub : V ⊆ axisTube ρ Λ)
    (g : Gradient d.a.p A) (law : AngularHistory r.system x V W q D X H) :
    ∀ᵐ z ∂volume.restrict V, ContinuousWithinAt (fun s => q s z) (Icc (0:ℝ) 10) 0 →
      20^2 ≤ G z → 6.8 * (Real.sqrt (G z))^3 < 8.4e22 * A * W * q 0 z := by
  let J := fun t z => Real.sqrt (G z) * (Gyro.gross x.control t * G z - (1+x.control.C t))
    - 8.4e22 * A * W * q t z
  have a : ∀ᵐ t ∂volume.restrict (Ioo (0:ℝ) 10), ∀ᵐ z ∂volume.restrict V, J t z ≤ 0 :=
    (rec.uniform_price env sub g law).mono fun _ m => m.mono fun _ k => sub_nonpos.mpr k
  filter_upwards [Brightness.launch_limit a] with z hz w strong
  have n : (0:ℝ) ∈ Icc 0 10 := by norm_num
  have y : ContinuousWithinAt (fun t => J t z) (Icc (0:ℝ) 10) 0 :=
    (continuousWithinAt_const.mul (((Gyro.continuous_gross x.control 0 n).mul
      continuousWithinAt_const).sub (continuousWithinAt_const.add
        (x.control.continuous_C 0 n)))).sub (continuousWithinAt_const.mul w)
  have price := sub_nonpos.mp (hz y)
  apply cubic_price strong price
  have m : 6.9 ≤ Gyro.gross x.control 0 := by
    rw [Gyro.gross_eq x.control n]
    exact Gyro.launch x.control
  have v := mul_le_mul_of_nonneg_right m (le_trans (by norm_num) strong)
  linarith only [strong,v,Gyro.cooling_launch x.control]

/-- For a given preparation and angular power bound one cannot keep
startup below 0.65 and scale the field arbitrarily high, even when
choosing all brightness profiles afresh. -/
def UniformExclusion {Y : Set Space} {a : Preparation} {u : ℝ}
    (s : SI.System Y) (x : Zone a u 1) (V : Set Space) (W : ℝ) :=
  ∀ q D X H : ℝ → Space → ℝ, (∀ᵐ z ∂volume.restrict V,
    q 0 z ≤ 0.65 ∧ ContinuousWithinAt (fun t => q t z) (Icc (0:ℝ) 10) 0) →
      ¬ AngularHistory s x V W q D X H

theorem Record.uniform_exclusion (rec : d.Record p o draw E₀ B₀ Z F r)
    (env : MagneticEnvelope d ε ρ Λ M G) (he : 0 < ε)
    (g : Gradient d.a.p A) (nw : 0 ≤ W)
    {U : ℝ} (pu : 20 ≤ U) (high : U < magneticUnit ε * (d.l/2))
    (price : 8.4e22*A*W*0.65 ≤ 6.8*U^3) :
    UniformExclusion r.system x (axisTube (ρ/2) Λ) W := by
  intro q D X H init law
  have : NeBot (ae (volume.restrict (axisTube (ρ/2) Λ))) := by
    apply ae_neBot.mpr
    intro k
    have w := Measure.restrict_apply_univ (μ := volume) (axisTube (ρ/2) Λ)
    rw [k,FunLike.coe_zero,Pi.zero_apply] at w
    exact env.cone.inner.positive.ne w
  have h := rec.uniform_launch env env.interior_sub g law
  obtain ⟨z,hz,⟨b,j⟩,k⟩ :=
    ((ae_restrict_mem env.cone.inner.op.measurableSet).and (init.and h)).exists
  have f := env.cone.inner.high r he high rec.protected_core.undisturbed 0 (by norm_num) z hz
  have l : U < Real.sqrt (G z) := by
    rw [env.agrees r rec.protected_core.undisturbed 0 (by norm_num) z (env.interior_sub hz),
      Real.sqrt_sq (norm_nonneg _)]
    exact f
  have i := (Real.lt_sqrt (by norm_num : (0:ℝ) ≤ 20)).mp (pu.trans_lt l)
  have n := g.positive
  have m := mul_le_mul_of_nonneg_left b (show 0 ≤ 8.4e22*A*W by positivity)
  have y := pow_le_pow_left₀ (le_trans (by norm_num) pu) l.le 3
  linarith only [m,y,price,k j i.le]


end Device
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
