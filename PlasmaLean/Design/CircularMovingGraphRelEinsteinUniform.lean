/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelEinsteinGradient

/-! # Uniform measured bound for changing radiation spectra -/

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

/-- The brightness and emission templates can be different at every
point and time, and on every device. Only the *mass bound* W on the
angular envelope is held fixed. Frequency scaling for brightness alone
imposes no shape restriction at positive field. -/
def AngularReading (W b q D : ℝ) (μ : Measure Space) : Prop :=
  ∃ σ P θ J, Doppler.Envelope P σ ∧ σ.real univ ≤ W ∧ Occupation θ ∧ Overlap P θ J ∧
    q = stock (light b 1 θ) ∧ D = returnPower (radiation b P) (light b 1 θ) μ

theorem unscale {b : ℝ} (p : 0 < b) (θ : ℝ → ℝ) :
    light b 1 (fun ν => θ (b*ν)) = θ := by
  funext ν
  rw [Similarity.light,one_mul,mul_div_cancel₀ _ p.ne']

variable {V : Set Space} {q D X H : ℝ → Space → ℝ} {W A : ℝ}

/-- At the measured phase, stock controls absorption for every
admissible spectrum. There is no brightness derivative in the bound. -/
theorem Record.uniform_reading (rec : d.Record p o draw E₀ B₀ Z F r)
    (env : MagneticEnvelope d ε ρ Λ M G)
    (g : Gradient d.a.p A) (ht : t ∈ Icc (0:ℝ) 10) :
    ∀ᵐ z ∂volume.restrict (axisTube ρ Λ),
      gyroReading r.system t z = Gyro.gross x.control t * G z ∧
      ∀ W q D, AngularReading W ‖r.system.B t z‖ q D (SI.phase (r.system.u 2) t z) →
        0 ≤ q ∧ Real.sqrt (G z) * |D| ≤ 8.4e22 * A * W * q := by
  filter_upwards [ae_restrict_mem env.cone.outer.op.measurableSet,
    rec.band_read env 1 ht,
    ae_restrict_of_ae_restrict_of_subset env.cone.outer.quiet
      (Gross.quiet x r rec.protected_core.positive ht)] with z hz measured phase
  refine ⟨measured.2.1.trans (Brightness.emitted x.control env.continuous 1 ht z),?_⟩
  have p : 0 < G z := lt_of_lt_of_le (by norm_num) (env.lower z)
  have y : Real.sqrt (G z) = ‖r.system.B t z‖ := by
    rw [env.agrees r rec.protected_core.undisturbed t ht z hz,Real.sqrt_sq (norm_nonneg _)]
  have m := (Real.sqrt_pos.mpr p).trans_eq y
  rintro W _ _ ⟨σ,P,θ,J,a,b,c,j,rfl,rfl⟩
  rw [phase 2,y]
  refine ⟨?_,a.scaled x g ht c j m b⟩
  rw [Similarity.energy m]
  exact mul_nonneg (by positivity) c.stock_nonneg

def AngularHistory {Y : Set Space} {a : Preparation} {u : ℝ} (s : SI.System Y)
    (x : Zone a u 1) (V : Set Space) (W : ℝ) (q D X H : ℝ → Space → ℝ) : Prop :=
  ∀ᵐ t ∂volume.restrict (Ioo (0:ℝ) 10), ∀ᵐ z ∂volume.restrict V,
    H t z ≤ 1 ∧ WithReturn s x D X H t z ∧
      AngularReading W ‖s.B t z‖ (q t z) (D t z) (SI.phase (s.u 2) t z)

/-- No time regularity on spectra, the emissivity envelope or the
heating history is required for this pointwise-in-time inequality. -/
theorem Record.uniform_price (rec : d.Record p o draw E₀ B₀ Z F r)
    (env : MagneticEnvelope d ε ρ Λ M G) (sub : V ⊆ axisTube ρ Λ)
    (g : Gradient d.a.p A) (law : AngularHistory r.system x V W q D X H) :
    ∀ᵐ t ∂volume.restrict (Ioo (0:ℝ) 10), ∀ᵐ z ∂volume.restrict V,
      Real.sqrt (G z) * (Gyro.gross x.control t * G z - (1+x.control.C t)) ≤
        8.4e22 * A * W * q t z := by
  filter_upwards [law,ae_restrict_mem measurableSet_Ioo] with t ht k
  have j := Ioo_subset_Icc_self k
  filter_upwards [ht,ae_restrict_of_ae_restrict_of_subset sub (rec.uniform_reading env g j)]
    with z hz measured
  have w := necessary j hz.2.1
  rw [measured.1] at w
  apply le_trans _ (measured.2 W _ _ hz.2.2).2
  exact mul_le_mul_of_nonneg_left (by linarith only [w,hz.1,le_abs_self (D t z)]) (Real.sqrt_nonneg _)


end Device
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
