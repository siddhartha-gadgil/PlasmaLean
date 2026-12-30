/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedPassageRiceEulerColored

/-! # Expectation lower bound by a decorated directional trace -/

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

/-- Full time, position and momentum flux through one side of a surface. -/
def flux (j : Chart A X) (x : Zone k c 1) (i : Fin 4) (σ : ℝ) (g : Kinetic.State → ℝ) :=
  ∫ z in block x i ×ˢ Gross.angles,
    faceWeight x X i z * (max (j.speed i σ z) 0 * g (Chart.mark X z))

theorem cost (j : Chart A X) (r : Measurement d) (h : d.Preserved y r.cells)
    (reg : Cuts.Regular D) (q : closure A ⊆ protectedSI v W w Λ)
    (o : protectedSI v W w Λ ⊆ D) (p : Process D r.system i P)
    (m : U ∈ tests r.system i) (t : admissible D r.system i U) (σ : ℝ) :
    -σ * (∫ z, bill U (side A) (side A) z ∂P) =
      ∫ z in block x i ×ˢ Gross.angles,
        faceWeight x X i z * (j.speed i σ z * U.1 (Chart.mark X z)) := by
  obtain ⟨_,l,χ,b⟩ := window j.reg protectedSI_open q
  exact tendsto_nhds_unique
    ((smooth_limit reg j.reg p m t b.smooth b.bounded b.tends).const_mul (-σ))
    (j.boundary_limit b r h reg l (l.trans o) m σ)

theorem Budget.lower (a : Budget A σ P) (j : Chart A X)
    (r : Measurement d) (h : d.Preserved y r.cells)
    (reg : Cuts.Regular D) (q : closure A ⊆ protectedSI v W w Λ)
    (o : protectedSI v W w Λ ⊆ D) (p : Process D r.system i P)
    (c : Continuous g) (b : ∀ s ∈ chamber D r.system i 0 10, g s ∈ Icc (0:ℝ) 1)
    (e : ∀ z ∈ block x i ×ˢ angularCell, g (Chart.mark X z) ∈ Icc (0:ℝ) 1) :
    flux j x i σ g ≤ ∫ z, marked A σ g z ∂P := by
  have k : IsCompact (block x i ×ˢ angularCell) :=
    (block_compact x i).prod (isCompact_Icc.prod isCompact_Icc)
  obtain ⟨u,m,l,v,t,w⟩ := select_mark j k reg r.system i σ c b e
  have z := faceWeight_cont x i j.smooth
  have f : Continuous (fun z => faceWeight x X i z * j.speed i σ z) :=
    z.mul j.speed_cont
  have r₀ : Tendsto (fun n => ∫ z in block x i ×ˢ Gross.angles,
      faceWeight x X i z * (j.speed i σ z * (u n).1 (Chart.mark X z))) atTop
      (𝓝 (flux j x i σ g)) := by
    have dom : ∀ᵐ z ∂volume.restrict (block x i ×ˢ Gross.angles), z ∈ block x i ×ˢ angularCell := by
      filter_upwards [ae_restrict_mem ((block_compact x i).measurableSet.prod
        (measurableSet_Ioc.prod measurableSet_Ioc))] with z b
      exact ⟨b.1,angles_le b.2⟩
    refine tendsto_integral_of_dominated_convergence (fun z => ‖faceWeight x X i z * j.speed i σ z‖)
      (fun n => (z.mul (j.speed_cont.mul
        ((value_smooth (m n)).continuous.comp j.mark_cont))).aestronglyMeasurable)
      (incident_int (block_compact x i) f.norm) ?_ ?_
    · intro n
      filter_upwards [dom] with z k
      rw [← mul_assoc,norm_mul,Real.norm_eq_abs ((u n).1 (Chart.mark X z)),
        abs_of_nonneg (t n z k).1]
      exact mul_le_of_le_one_right (norm_nonneg _) (t n z k).2
    filter_upwards [dom] with z k
    exact (w z k).const_mul _
  have r₁ := (error_limit.mul_const (∫ z, total A σ z ∂P)).const_add (∫ z, marked A σ g z ∂P)
  rw [zero_mul,add_zero] at r₁
  apply le_of_tendsto_of_tendsto r₀ r₁
  filter_upwards with n
  rw [← cost j r h reg q o p (m n) (l n)]
  exact a.signed reg j.reg p c b (m n) (l n) (error_pos n).le (v n)

end Tally

end Rice
end Orbit.Magnetic.Passage
end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
