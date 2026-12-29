/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelEinsteinTemplate

/-! # Measured heat laws with arbitrary frequency-dilated brightness profiles -/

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

/-- Stock and net absorption at a single point, evaluated on the same
non-flat incident spectrum. The amplitude is otherwise arbitrary. -/
def SelfSimilar {W : Set Space} (s : SI.System W)
    (S : ℝ → Measure ℝ) (θ : ℝ → ℝ) (q D t : ℝ) (z : Space) : Prop :=
  ∃ A : ℝ, q = stock (light ‖s.B t z‖ A θ) ∧
    D = returnPower (radiation ‖s.B t z‖ S) (light ‖s.B t z‖ A θ) (SI.phase (s.u 2) t z)

theorem Record.nonflat_read (rec : d.Record p o draw E₀ B₀ Z F r)
    (env : MagneticEnvelope d ε ρ Λ M G)
    (shape : Template x.control.p S θ) (ht : t ∈ Icc (0:ℝ) 10) :
    ∀ᵐ z ∂volume.restrict (axisTube ρ Λ),
      gyroReading r.system t z = Gyro.gross x.control t * G z ∧
      ∀ q D, SelfSimilar r.system S θ q D t z →
        D = efficiency x.control S θ t / Real.sqrt (G z) * q := by
  filter_upwards [ae_restrict_mem env.cone.outer.op.measurableSet,
    rec.band_read env 1 ht,
    ae_restrict_of_ae_restrict_of_subset env.cone.outer.quiet
      (Gross.quiet x r rec.protected_core.positive ht)] with z hz measured phase
  refine ⟨measured.2.1.trans (Brightness.emitted x.control env.continuous 1 ht z),?_⟩
  have p : 0 < G z := lt_of_lt_of_le (by norm_num) (env.lower z)
  have g : Real.sqrt (G z) = ‖r.system.B t z‖ := by
    rw [env.agrees r rec.protected_core.undisturbed t ht z hz,Real.sqrt_sq (norm_nonneg _)]
  rintro _ _ ⟨A,rfl,rfl⟩
  rw [phase 2,g]
  exact shape.read x ht ((Real.sqrt_pos.mpr p).trans_eq g) A

/-- Common normalized spectral shapes, with freely varying brightness
amplitude and arbitrary external power subject to the thermal ceiling. -/
def SpectralHistory {W : Set Space} {a : Preparation} {u : ℝ} (s : SI.System W)
    (x : Zone a u 1) (V : Set Space) (S : ℝ → Measure ℝ) (θ : ℝ → ℝ)
    (q D X H : ℝ → Space → ℝ) : Prop :=
  ∀ᵐ t ∂volume.restrict (Ioo (0:ℝ) 10), ∀ᵐ z ∂volume.restrict V,
    H t z ≤ 1 ∧ WithReturn s x D X H t z ∧ SelfSimilar s S θ (q t z) (D t z) t z

theorem Record.nonflat_launch (rec : d.Record p o draw E₀ B₀ Z F r)
    (env : MagneticEnvelope d ε ρ Λ M G) (sub : V ⊆ axisTube ρ Λ)
    (shape : Template x.control.p S θ) (law : SpectralHistory r.system x V S θ q D X H) :
    ∀ᵐ z ∂volume.restrict V,
      ContinuousWithinAt (fun s => q s z) (Icc (0:ℝ) 10) 0 →
        Gyro.gross x.control 0 * G z - efficiency x.control S θ 0 / Real.sqrt (G z) * q 0 z
          ≤ 1 + x.control.C 0 := by
  let J := fun t z => Gyro.gross x.control t * G z -
    efficiency x.control S θ t / Real.sqrt (G z) * q t z - (1 + x.control.C t)
  have a : ∀ᵐ t ∂volume.restrict (Ioo (0:ℝ) 10), ∀ᵐ z ∂volume.restrict V, J t z ≤ 0 := by
    filter_upwards [law,ae_restrict_mem measurableSet_Ioo] with t ht k
    have j := Ioo_subset_Icc_self k
    filter_upwards [ht,ae_restrict_of_ae_restrict_of_subset sub (rec.nonflat_read env shape j)]
      with z hz measured
    have w := necessary j hz.2.1
    rw [measured.1,measured.2 _ _ hz.2.2] at w
    exact sub_nonpos.mpr (w.trans (add_le_add_left hz.1 _))
  filter_upwards [Brightness.launch_limit a] with z hz w
  have n : (0:ℝ) ∈ Icc 0 10 := by norm_num
  apply sub_nonpos.mp
  apply hz
  exact (((Gyro.continuous_gross x.control 0 n).mul continuousWithinAt_const).sub
    (((efficiency_cont x.control S θ 0 n).div_const _).mul w)).sub
      (continuousWithinAt_const.add (x.control.continuous_C 0 n))


end Device
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
