/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedOrbitMagneticBoth
public import PlasmaLean.Design.CircularMovingGraphRelResolvedRapidTransfer

/-! # Rapid-scattering estimate from the unweighted residence time -/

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

variable {L₀ M₀ t : ℝ} {j : PulseSpecies}

namespace Rapid


def density (b : Family J x (Spatial.chargeUnit ε) M 10) (i : Fin 4) :=
  (entryDensity b i).toReal + Occupation.amount x i 0

theorem density_nonneg (b : Family J x (Spatial.chargeUnit ε) M 10) (i : Fin 4) :
    0 ≤ density b i :=
  add_nonneg ENNReal.toReal_nonneg (Occupation.amount_nonneg _ _ _)

theorem measured (h : Measured r y K C) (f : Geometry k v ε U)
    (o : expand Λ k.Ω ⊆ shieldInner v W w Λ)
    (obs : ObservationDomain v W w Λ A D)
    (g : Gross.Tree.Kinetic.Process D r.system i R)
    (u : Support b i P) (s : Ready k i P L₀)
    (q₀ : 1 ≤ SI.light*Λ) (a : 1 ≤ α i.castSucc.castSucc)
    (p : 0 < ρ) (v₀ : L₀ ≤ Real.sqrt (α i.castSucc.castSucc) * (SI.light*Λ*ρ))
    (c : 10*ρ < k.δ) :
    R.real (reaching U (SI.light*Λ)) ≤
      (SI.light*Λ)^3 * volume.real (k.strip (3*ρ)) * density b i := by
  obtain ⟨φ,m⟩ := s q₀ a p v₀ c (aligned h f.identifies o) (by
    intro z
    rw [frequency,r.rate_eq])
  have l := mul_pos light_pos d.length
  have h₀ := h.preserved
  have q : shell k (SI.light*Λ) ρ ⊆ protectedSI v W w Λ :=
    fun _ y => inside_zone o (k.strip_subset (by linarith only [c,p] : 3*ρ < k.δ) y)
  have z := shell_meas k (SI.light*Λ) ρ
  have b₁ := q.trans obs.inner
  have t : volume (shell k (SI.light*Λ) ρ) ≠ ⊤ :=
    measure_ne_top_of_subset b₁ obs.regular.bd.measure_lt_top.ne
  have j := detect m g (path_cap h₀ o u g) f.marks
  have e := Occupation.localized r h₀ obs.regular z q i g m.mem (sq_pos_of_pos p) j
    (b₀:=1) (b₁:=0) (b₂:=0) ((occupied_cap h₀ o u.phase obs.regular).mono m.cost)
  refine e.trans ((add_le_add (localized_entries m g (incoming_cap h₀ o u)) le_rfl).trans_eq ?_)
  rw [inter_eq_self_of_subset_left b₁,measureReal_def,density_entries h₀ g z q b₁ t,
    ENNReal.toReal_mul,← measureReal_def,← mul_add,shell,
    Dilation.volume_scale l (k.strip_measurable _)]
  simp [density,Occupation.cost]

end Rapid

end Magnetic

end Orbit
end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
