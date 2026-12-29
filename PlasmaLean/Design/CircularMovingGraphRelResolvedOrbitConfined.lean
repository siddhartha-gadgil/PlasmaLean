/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedOrbitRational

/-! # A magnetic strip of width independent of the computational stop -/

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

variable {s ℓ : ℝ}

def Collar.Confined (k : Collar B) (U : Set Space) (ℓ s : ℝ) (z : Book) : Prop :=
  ∀ t ∈ Icc (z first).1 (z last).1, trace ℓ z t ∈ U →
    MapsTo (trace ℓ z) (Icc (z first).1 t) (k.strip s)

theorem confined (h : Measured r y K C) (e : Identifies k v ε)
    (o : expand Λ k.Ω ⊆ shieldInner v W w Λ)
    (g : Controlled D r.system i R) (a : α i.castSucc.castSucc = 0)
    (m : Radius x i P) (le : k.window (SI.light*Λ) i P ≤ s)
    (sn : 0 ≤ s) (small : s < k.δ) (cover : U ⊆ k.sheet) :
    ∀ᵐ z ∂R, k.Confined U (SI.light*Λ) s z := by
  filter_upwards [collisionless g a,positive_life h.preserved o m g.toProcess] with z f p
  intro t ht j u l
  have hit := cover j
  rcases f.moves.ordered.eq_or_lt with w|w
  · have q : u = t := l.2.antisymm (ht.2.trans (w.ge.trans l.1))
    rw [q]
    exact ⟨subset_closure hit.1,by rw [hit.2,abs_zero]; exact sn⟩
  have z := f.before (aligned h e o) (mul_pos light_pos d.length) (p w)
    (le.trans_lt small) hit ht l
  exact ⟨z.1,z.2.trans le⟩

theorem mass_le_residents (q : ∀ᵐ z ∂R, k.Confined U ℓ s z) (t : ℝ) :
    R (targets U ℓ t) ≤ R (Crossing.residents (Dilation.back ℓ ⁻¹' k.strip s) t) := by
  apply measure_mono_ae
  filter_upwards [q] with z a
  rintro ⟨j,u,v,h⟩
  exact ⟨j,a u ⟨j.1.trans v.1,v.2⟩ h ⟨j.1,v.1⟩⟩

theorem initial_bound (h : Measured r y K C)
    (o : expand Λ k.Ω ⊆ shieldInner v W w Λ)
    (obs : ObservationDomain v W w Λ A D)
    {j : PulseSpecies} (g : Gross.Tree.Kinetic.Process D r.system (position j) R)
    (q : ∀ᵐ z ∂R, k.Confined U (SI.light*Λ) s z) (n : s < k.δ) :
    R (targets U (SI.light*Λ) 0) ≤ ENNReal.ofReal
      ((SI.light*Λ)^3 * volume.real (k.strip s) * (10^20 * launchShare j)) := by
  have l := mul_pos light_pos d.length
  have u := k.strip_measurable s
  have m : MeasurableSet (Dilation.back (SI.light*Λ) ⁻¹' k.strip s) :=
    u.preimage (show Continuous (Dilation.back (SI.light*Λ)) by unfold Dilation.back; fun_prop).measurable
  have z : Dilation.back (SI.light*Λ) ⁻¹' k.strip s ⊆ protectedSI v W w Λ :=
    fun _ i => inside_zone o (k.strip_subset n i)
  have b := mass_le_residents q 0
  rw [r.residents_at_zero h.preserved obs m z j g,
    r.stock h.preserved m z j,Dilation.volume_scale l u] at b
  exact b

end Orbit
end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
