/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedPassageRiceEulerComplement

/-! # Extending marked totals by affine rescaling on compact sets -/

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

variable {g' : Kinetic.State → ℝ} {C : ℝ}

theorem compact_fit {K : Set Kinetic.State} (a : IsCompact K) (c : Continuous g) :
    ∃ C : ℝ, ∃ g' : Kinetic.State → ℝ, Continuous g' ∧
      (∀ s ∈ K, g' s ∈ Icc (0:ℝ) 1) ∧ ∀ s, g s = 2*C * g' s - C := by
  obtain ⟨M,l⟩ := a.exists_bound_of_continuousOn c.continuousOn
  let C := max M 1
  have p : 0 < C := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  refine ⟨C,fun s => (g s+C)/(2*C),(c.add continuous_const).div_const _,?_,?_⟩
  · intro s m
    have u := (l s m).trans (le_max_left M (1:ℝ))
    rw [Real.norm_eq_abs,abs_le] at u
    change -C ≤ g s ∧ g s ≤ C at u
    constructor
    · exact div_nonneg (by linarith) (by positivity)
    rw [div_le_iff₀ (by positivity : 0 < 2*C)]
    linarith
  intro s
  field_simp
  ring

theorem grid_affine (a : ∀ s, g s = 2*C * g' s - C)
    (A : Set Space) (σ : ℝ) (n : ℕ) (z : Kinetic.Book) :
    grid A σ g n z = 2*C * grid A σ g' n z - C * grid A σ (fun _ => 1) n z := by
  simp only [grid,reading,Finset.mul_sum,← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro j _
  rw [a]
  ring

theorem Budget.affine (a : Budget A σ P) (p : Process D Y i P)
    (c : Continuous g') (k : ∀ s ∈ chamber D Y i 0 10, g' s ∈ Icc (0:ℝ) 1)
    (l : ∀ s, g s = 2*C * g' s - C) :
    (∀ᵐ z ∂P, Tendsto (fun n => grid A σ g (mesh n) z) atTop (𝓝 (marked A σ g z))) ∧
    Integrable (marked A σ g) P ∧
    (∫ z, marked A σ g z ∂P) =
      2*C * (∫ z, marked A σ g' z ∂P) - C * (∫ z, marked A σ (fun _ => 1) z ∂P) := by
  have u : ∀ s ∈ chamber D Y i 0 10, (1:ℝ) ∈ Icc (0:ℝ) 1 :=
    fun _ _ => ⟨zero_le_one,le_rfl⟩
  let F := fun z => 2*C * marked A σ g' z - C * marked A σ (fun _ => 1) z
  have e : ∀ᵐ z ∂P, Tendsto (fun n => grid A σ g (mesh n) z) atTop (𝓝 (F z)) := by
    filter_upwards [a.limit p c k,a.limit p continuous_const u] with z h v
    simp only [grid_affine l]
    exact (h.const_mul _).sub (v.const_mul _)
  have w : marked A σ g =ᵐ[P] F := e.mono fun _ h => h.limsup_eq
  have h := (a.marked_int p c k).const_mul (2*C)
  have j := (a.marked_int p continuous_const u).const_mul C
  refine ⟨?_,(h.sub j).congr w.symm,?_⟩
  · filter_upwards [e,w] with z r k
    rwa [k]
  rw [integral_congr_ae w]
  dsimp only [F]
  rw [integral_sub h j,integral_const_mul,integral_const_mul]

end Tally

end Rice
end Orbit.Magnetic.Passage
end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
