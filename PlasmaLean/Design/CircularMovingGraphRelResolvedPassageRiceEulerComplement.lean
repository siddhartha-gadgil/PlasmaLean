/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedPassageRiceEulerTrace

/-! # Recovering equality from total mass and the complementary mark -/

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

variable {A D : Set Space} {i : Fin 4} {n : Space} {ℓ : ℝ}
open Gross.Tree.Kinetic
namespace Orbit.Magnetic.Passage

namespace Rice
open Gross Gross.Tree Gross.Transition
open CoilControl.Newton Sheet
open scoped Classical
variable {X : Gross.Angle → Space} {R Z : ℝ → ℝ → ℝ} {σ : ℝ}

namespace Tally
variable {Y : SI.System W} {P : Measure Kinetic.Book} {z : Kinetic.Book}
  {g : Kinetic.State → ℝ} {U : Transition.Jet Kinetic.State}

variable {k : Preparation}

def restMark (g : Kinetic.State → ℝ) (s : Kinetic.State) := 1 - g s

theorem rest_range {s : Kinetic.State} (e : g s ∈ Icc (0:ℝ) 1) :
    restMark g s ∈ Icc (0:ℝ) 1 :=
  ⟨sub_nonneg.mpr e.2,sub_le_self _ e.1⟩

theorem rest_flux (j : Chart A X) (x : Zone k c 1) (i : Fin 4) (σ : ℝ) (c : Continuous g) :
    flux j x i σ g + flux j x i σ (restMark g) = j.positive x i σ := by
  have a {f : Kinetic.State → ℝ} (h : Continuous f) :
      IntegrableOn (fun z => faceWeight x X i z *
        (max (j.speed i σ z) 0 * f (Chart.mark X z))) (block x i ×ˢ Gross.angles) :=
    incident_int (block_compact x i) ((faceWeight_cont x i j.smooth).mul
      ((j.speed_cont.max continuous_const).mul (h.comp j.mark_cont)))
  rw [flux,flux,← integral_add (a c) (a (f:=restMark g) (continuous_const.sub c))]
  apply integral_congr_ae
  filter_upwards with z
  unfold restMark
  ring

theorem rest_grid (A : Set Space) (σ : ℝ) (g : Kinetic.State → ℝ) (n : ℕ) (z : Kinetic.Book) :
    grid A σ g n z + grid A σ (restMark g) n z = changes σ (side A z) n := by
  rw [grid,grid,reading,reading,← Finset.sum_add_distrib,changes]
  apply Finset.sum_congr rfl
  intro j _
  unfold mass restMark
  ring

theorem Budget.complement (a : Budget A σ P) (p : Process D Y i P)
    (c : Continuous g) (k : ∀ s ∈ chamber D Y i 0 10, g s ∈ Icc (0:ℝ) 1) :
    (∫ z, marked A σ g z ∂P) + (∫ z, marked A σ (restMark g) z ∂P) ≤
      (∫⁻ z, passages A σ z ∂P).toReal := by
  have h : Continuous (restMark g) := continuous_const.sub c
  have v := fun s u => rest_range (k s u)
  rw [← a.mean_total]
  apply le_of_tendsto ((a.mean_limit p c k).add (a.mean_limit p h v))
  filter_upwards with n
  rw [← integral_add (a.grid_int p c k _) (a.grid_int p h v _)]
  apply integral_mono_ae ((a.grid_int p c k _).add (a.grid_int p h v _)) a.total_int
  filter_upwards [a.bounded] with z b
  exact (rest_grid A σ g (mesh n) z).trans_le (b _)

/-- A total upper bound suffices for equality with every continuous
observable in the interval, including marks depending jointly on time,
position and velocity. -/
theorem marked_eq (j : Chart A X) (r : Measurement d) (h : d.Preserved y r.cells)
    (reg : Cuts.Regular D) (q : closure A ⊆ protectedSI v W w Λ)
    (o : protectedSI v W w Λ ⊆ D) (p : Process D r.system i P)
    (upper : (∫⁻ z, passages A σ z ∂P) ≤ ENNReal.ofReal (j.positive x i σ))
    (c : Continuous g) (b : ∀ s ∈ chamber D r.system i 0 10, g s ∈ Icc (0:ℝ) 1)
    (e : ∀ z ∈ block x i ×ˢ angularCell, g (Chart.mark X z) ∈ Icc (0:ℝ) 1) :
    (∫ z, marked A σ g z ∂P) = flux j x i σ g := by
  have a : Budget A σ P := ⟨j.reg.op.measurableSet,(upper.trans_lt ENNReal.ofReal_lt_top).ne⟩
  have l := a.lower j r h reg q o p c b e
  have v : Continuous (restMark g) := continuous_const.sub c
  have m := a.lower j r h reg q o p v
    (fun s u => rest_range (b s u)) (fun z u => rest_range (e z u))
  have n : 0 ≤ j.positive x i σ := by
    apply integral_nonneg_of_ae
    filter_upwards [ae_restrict_mem ((block_compact x i).measurableSet.prod
      (measurableSet_Ioc.prod measurableSet_Ioc))] with z g
    exact mul_nonneg (mul_nonneg (Gross.density_nonneg x i g.1.2.1 _) (norm_nonneg _))
      (le_max_right _ _)
  have u := (a.complement p c b).trans (ENNReal.toReal_mono ENNReal.ofReal_ne_top upper)
  rw [ENNReal.toReal_ofReal n,← rest_flux j x i σ c] at u
  exact le_antisymm (by linarith) l

end Tally

end Rice
end Orbit.Magnetic.Passage
end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
