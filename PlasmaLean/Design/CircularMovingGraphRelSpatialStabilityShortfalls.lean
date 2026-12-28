/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialStabilityLowerChain

/-! # SI shortfalls relative to the preassigned core thresholds -/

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

open Cuts
open Bath.Burn.Retain
namespace Balancing


open Contract SI.System Burn.Operating
variable {a : Rel.Kernel.Preparation} {c t : ℝ} {x : Rel.Kernel.Zone a c 1}
    {P : Parameters} {u : ℝ → Space → Cell}
    {W E Z : Set Space} {σ : SI.System W} {k : Finset Index}

def halfHeat : ℝ := 0.45*Fusion.keV*(10^20)
def halfCount : ℝ := 0.001*(10^20)
def reserve : ℝ := min halfHeat halfCount

theorem reserve_pos : 0 < reserve := by
  have := joule
  unfold reserve halfHeat halfCount
  positivity

def shortfall (b : ℝ → ℝ) (cost : ℝ) (f : Reading) : Reading :=
  fun t z => (10^20 * b t - cost) - f t z

def triplet : Finset PulseSpecies := by
  classical
  exact {.electron,.deuterium,.tritium}

theorem in_triplet (i : PulseSpecies) : i ∈ triplet := by
  classical
  cases i <;> simp [triplet]

def missed (x : Rel.Kernel.Zone a c 1) (σ : SI.System W) (p : SI.Powers)
    (k : Finset Index) : Finset Reading := by
  classical
  exact insert (shortfall (fun t => Fusion.keV*x.measured t) halfHeat (energyDensity σ p k))
    (triplet.image (fun i : PulseSpecies =>
      shortfall (x.number i) halfCount (σ.u (position i)).number))

theorem missed_all {p : SI.Powers} {F : Reading → Prop}
    (h : F (shortfall (fun t => Fusion.keV*x.measured t) halfHeat (energyDensity σ p k)))
    (n : ∀ i : PulseSpecies, F (shortfall (x.number i) halfCount (σ.u (position i)).number)) :
    ∀ f ∈ missed x σ p k, F f := by
  classical
  intro f hf
  unfold missed at hf
  rcases Finset.mem_insert.mp hf with rfl|l
  · exact h
  obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp l
  exact n i

theorem shortfall_blended {b : ℝ → ℝ} {cost : ℝ} {f : Reading}
    (a : ∀ t ∈ Retain.I, ‖b t‖ ≤ 1) (e : Blended W f) :
    Blended W (shortfall b cost f) := by
  have m (t) (ht : t ∈ Retain.I) : |10^20*b t - cost| ≤ 10^20 + |cost| := by
    refine (abs_sub _ _).trans (add_le_add ?_ le_rfl)
    rw [abs_mul,abs_of_nonneg (by norm_num : (0:ℝ) ≤ 10^20)]
    exact mul_le_of_le_one_right (by norm_num) (a t ht)
  have j := (LinearReading.blended (W:=W) constant).scale m
  simp only [mul_one] at j
  exact j.sub e

theorem missed_blended (x : Rel.Kernel.Zone a c 1) (σ : SI.System W) (p : SI.Powers)
    (g : Grid E W k) (me : MeasurableSet W) :
    ∀ f ∈ missed x σ p k, Blended W f :=
  missed_all (shortfall_blended (fun _ ht => (zone_bound x ht).2.1) (thermal σ p g me))
    (fun i => shortfall_blended (fun _ ht => (zone_bound x ht).1 i) (particles σ i))

theorem missed_bound (x : Rel.Kernel.Zone a c 1)
    (th : Spatial.Thermal σ a.p P u) (p : SI.Powers)
    (g : Grid E W k) (s : Z ⊆ E) :
    Below Z (missed x σ p k) (10^20) := by
  refine missed_all ?_ ?_
  · intro t ht
    filter_upwards [g.cover.filter_mono (ae_mono (Measure.restrict_mono s le_rfl))] with z h
    obtain ⟨j,m,b⟩ := h
    unfold shortfall halfHeat
    linarith only [center_nonneg (p:=p) th (t:=t) m b,
      le_trans (le_abs_self _) (zone_bound x ht).2.1,joule]
  intro i t ht
  filter_upwards with z
  unfold shortfall halfCount
  rw [SI.phase_number]
  linarith only [le_trans (le_abs_self _) ((zone_bound x ht).1 i),
    show 0 ≤ (SI.phase (σ.u (position i)) t z).real univ from measureReal_nonneg]

end Balancing

end Stability

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
