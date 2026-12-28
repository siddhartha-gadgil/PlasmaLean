/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialStabilityObserved

/-! # Measured ledger from weak SI balances and exterior vacancy -/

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

open Pulse SheetRun
namespace Stability

open Contract Cuts Burn.Operating Retain
variable {A O E B W D : Set Space} {U : ℝ → Set Space} {M : ℝ}
  {s : Signals} {v : PulseVolume 10}

variable {K : Set Space} {k : Finset (Fin 3 → ℤ)} {tol : ℝ}

/-- No quiet bulk hypothesis is needed for the exact balances,
the measured thermal correction, or the measured opening bounds. -/
theorem observe {s : SI.System W} {p : SI.Powers}
    (n : Nested A O E B U) (sub : E ⊆ W) (mw : MeasurableSet W)
    (g : Grid E W k) (m : s.Sources p) (i : Fractional tol A O (s.signals p))
    (d : tol ≤ 1) (cp : IsCompact K) (inside : K ⊆ E)
    (off : ∀ t ∈ Retain.I, ∀ᵐ z, z ∉ K → s.Vacant t z)
    (L : ℝ) (electric : ℝ → ℝ → ℝ) {w : Plant} (pw : w.Safe) :
    ∃ h, Observed n (s.signals p) s.meter k L tol electric h := by
  have fin : volume E ≠ ⊤ := n.reg_E.bd.measure_lt_top.ne
  obtain ⟨_,l⟩ := system_data mw fin m
  have time : Timed U (s.signals p) := Timed.of_spacetime n (m.nuclear.timed fin)
    (m.heat.timed fin) (m.lightLoss.timed fin) (m.other.timed fin) ((s.bounded_work p).timed fin)
  have zero (i) (t) (ht : t ∈ Retain.I) :
      ∀ᵐ z, z ∉ K → (s.signals p).current i t z = 0 :=
    (off t ht).mono fun _ h x => (h x).quiet _
  have pos : 0 < n.geometry.count (occupied O E) :=
    design_count_pos _ ⟨n.geometry.inner.trans n.occupied_mem.1,n.occupied_mem.2⟩
  have a := (mul_nonneg (sub_nonneg.mpr d) pos.le).trans (i.enclosing l n sub).1
  have valid := correction (s:=s) p g mw
  obtain ⟨h,r,e,read,ledger⟩ := l.register n sub a time cp inside zero
    (fun r => (s.meter.correction (s.signals p) k).bulk (U r))
    (fun _ hr => valid.primitive (n.reg _ (Ioc_subset_Icc_self hr))
      ((n.sub_E (Ioc_subset_Icc_self hr)).trans sub)) s.meter.profile L electric pw
  refine ⟨h,r,e,read,ledger,fun _ hr _ ht => centered l n sub g mw r hr ht,?_⟩
  intro z hz j
  rw [r.particles z hz 0 (by constructor <;> norm_num)]
  exact i.opening l n sub (Ioc_subset_Icc_self hz) j

end Stability

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
