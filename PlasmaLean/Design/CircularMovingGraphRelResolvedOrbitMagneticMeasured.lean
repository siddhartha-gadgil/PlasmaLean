/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedOrbitMagneticCost

/-! # Magnetic contact on the same kinetic histories at every nonnegative rate -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
open Fields MeasureTheory Set Filter Topology Metric
open Bath.Burn Bath.Burn.Rel
open scoped NNReal ENNReal ContDiff RealInnerProductSpace

open Layer
namespace Matched

open PhaseData CoilControl CoilControl.SmoothBoundary CurvedFace Dilute.FirstFlux
open Fields.QSRank Vacuum RelBackground
open scoped Classical

namespace Resolved
open Kernel Flight Flight.Species Rel.Mild MaxwellGroup
open Rel.Kernel.Local.Reaction (Parameters Activation)
open Rel.Transfer (Sensors)
open Rel.Transfer.Sensors (shift)
open scoped Interval

open Pulse SheetRun Column
open Pulse.Discrepancy Pulse.Discrepancy.Exterior Pulse.Discrepancy.Comparison
open Pulse.Exterior Mollifier
variable {τ β c ε M w Λ L F : ℝ} {v : Device τ β}
    {x : Zone v.a c 1} {y : Zone v.a c 0.9} {rate : Fin 6 → ℝ → ℝ}
    {S : ℝ → Ray.MatrixField} {u : Traces v} {J : Gaps u}
    {W : Set Space} {hi : Rel.Collision.A+7000 ≤ F}
    {b : Family J x (Spatial.chargeUnit ε) M 10} {a : Space} {z : ℝ → Space → Cell}

open Forms Contract

open Mild.Pulse.Spatial Cuts Bath.Burn.Retain
open Burn.Operating hiding I Layer SpatialLedger SpatialErrors
variable {α : Fin 6 → ℝ} {d : BalancedPulse b W S w Λ L F hi (fun i t => α i/t^3)}


open Gross.Tree.Kinetic

namespace Orbit

variable {A D U : Set Space} {B : Space → Space} {k : Collar B}
    {K C P : ℝ} {i : Fin 4} {R : Measure Book} {r : Measurement d}

variable {V Δ : ℝ} {H : Set Space}
open Gross.Tree.Kinetic.Joint

namespace Magnetic

variable {m : Mask k} {ℓ ρ : ℝ}


theorem occupied_cap (h : d.Preserved y r.cells)
    (o : expand Λ k.Ω ⊆ shieldInner v W w Λ) (p : Radius x i P) (reg : Cuts.Regular D) :
    ∀ᵐ s ∂occupied D r.system i 0 10, s ∈ zoneCap k (SI.light*Λ) P := by
  let Z := zoneCap k (SI.light*Λ) P
  have m : MeasurableSet Zᶜ := (closed_zone k _ _).measurableSet.compl
  let f := Zᶜ.indicator (1 : Phase → ℝ≥0∞)
  have e := Gross.Tree.Kinetic.Joint.Renewal.full_occupation reg r.system i
    (show Measurable f from measurable_const.indicator m)
  unfold f at e
  apply ae_iff.mpr
  change occupied D r.system i 0 10 Zᶜ = 0
  rw [← lintegral_indicator_one m,e]
  refine (lintegral_congr_ae ?_).trans lintegral_zero
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
  rw [lintegral_indicator_one m]
  exact ae_iff.mp (sample_cap h o p (Ioc_subset_Icc_self ht))

theorem protected_shell (o : expand Λ k.Ω ⊆ shieldInner v W w Λ)
    (n : Window k i (SI.light*Λ) P ρ) :
    shell k (SI.light*Λ) ρ ⊆ protectedSI v W w Λ :=
  fun _ a => inside_zone o (k.strip_subset (half_lt_self k.positive) (n.near a))

def burden (b : Family J x (Spatial.chargeUnit ε) M 10) (k : Collar B)
    (ℓ : ℝ) (i : Fin 4) (P V ρ α : ℝ) :=
  (entryDensity b i).toReal +
    Occupation.cost x i α (baseline k ℓ i P V ρ) (angular k ℓ i ρ) (variance k ℓ i ρ)

theorem measured_contacts (h : Measured r y K C) (f : Geometry k v ε U)
    (s : Smooth k) (o : expand Λ k.Ω ⊆ shieldInner v W w Λ)
    (obs : ObservationDomain v W w Λ A D)
    (g : Gross.Tree.Kinetic.Process D r.system i R)
    (u : Support b i P) (v₀ : 0 ≤ V) (v₁ : Speed i P V)
    (n : Window k i (SI.light*Λ) P ρ) (a : 0 ≤ α i.castSucc.castSucc) :
    R.real (reaching U (SI.light*Λ)) ≤
      (SI.light*Λ)^3 * volume.real (k.strip (3*ρ)) *
        burden b k (SI.light*Λ) i P V ρ (α i.castSucc.castSucc) := by
  obtain ⟨m⟩ := mask_exists k f.compact
  have l := mul_pos light_pos d.length
  have p := h.preserved
  have q := protected_shell o n
  have z := shell_meas k (SI.light*Λ) ρ
  have b₁ := q.trans obs.inner
  have c : volume (shell k (SI.light*Λ) ρ) ≠ ⊤ :=
    measure_ne_top_of_subset b₁ obs.regular.bd.measure_lt_top.ne
  have j := detect m n g (path_cap p o u g) f.marks
  have e := Occupation.localized r p obs.regular z q i g (detector_mem m _ _ _ s)
    (sq_pos_of_pos n.1) j (b₀:=baseline k (SI.light*Λ) i P V ρ)
    (b₁:=angular k (SI.light*Λ) i ρ) (b₂:=variance k (SI.light*Λ) i ρ) (by
      filter_upwards [occupied_cap p o u.phase obs.regular] with t y
      have w : 0 ≤ frequency r.system i t := by rw [frequency,r.rate_eq]; positivity
      exact on_reference m n l u.positive.le v₀ v₁ w y (aligned h f.identifies o))
  refine e.trans ((add_le_add (localized_entries m n g (incoming_cap p o u)) le_rfl).trans_eq ?_)
  rw [inter_eq_self_of_subset_left b₁,measureReal_def,density_entries p g z q b₁ c,
    ENNReal.toReal_mul,← measureReal_def,← mul_add,shell,
    Dilation.volume_scale l (k.strip_measurable _)]
  rfl

end Magnetic

end Orbit
end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
