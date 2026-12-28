/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialQuiet
public import PlasmaLean.Design.CircularMovingGraphRelSpatialAfterRelease

/-! # Exact force balance of the protected plasma over the whole pulse -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
open Bath.Burn Bath.Burn.Rel Rel.Mild CoilControl
open Rel.Kernel.Local.Reaction (Parameters)
open Rel.Transfer (Sensors)
open Fields MeasureTheory Set Filter Topology Metric Flight Flight.Species
open Pulse Cuts PhaseData
open Burn.Operating hiding I Layer SpatialLedger SpatialErrors

variable {tol : ℝ}

variable {K : Set Space} {l : ℝ} {j : Jet K 0} {A₀ B₀ D₀ E₀ : AnglePoint → Space}
    {a : Rel.Kernel.Preparation} {c ε : ℝ} {H : Space → Space}
    {v : TraceVacuum l j A₀ B₀ D₀ E₀} {x : Rel.Kernel.Zone a c 1} {y : Rel.Kernel.Zone a c 0.9}

open Bath.Burn.Retain PlasmaLean.Contract



open Spatial Stress Forms Contract Design.RationalStellarator PolynomialField
open MeteredRun Vacuum

variable {p : Poly} {u₁ u₂ : InteriorSeed p}
    {P : Parameters} {P₀ R N Q L C Λ : ℝ} {s : Sensors}
    {rate : Fin 6 → ℝ → ℝ} {W : Set Space}
    {r : MeteredRun v H x y ε P P₀ R N Q L s rate W C Λ tol}
    {m : Marked u₁ u₂ (v.field H) (core v.R v.z)}


open Fields.QSRank
open scoped RealInnerProductSpace ContDiff

private theorem weak_smooth_region {U : Set Space} {F : Space → Space} (op : IsOpen U)
    (sm : ContDiffOn ℝ 1 F U) (free : ∀ x ∈ U, fieldDiv F x = 0) :
    WeakSolenoidal U F := by
  intro ψ c k sub
  obtain ⟨G,reg,cp,h⟩ := localize op isClosed_univ sm free c k (fun _ j => sub j.1)
  rw [show (fun x => fderiv ℝ ψ x (F x)) = fieldDiv G from
    funext (fun x => (h x (mem_univ x)).2.symm)]
  exact ⟨integrable_fieldDiv reg cp.isCompact (fun _ j => image_eq_zero_of_notMem_tsupport j),
    integral_fieldDiv_eq_zero reg cp⟩

theorem constant_equilibrium {U : Set Space} {B : Space → Space}
    (v : VacuumField U B) (μ q : ℝ) : Equilibrium U μ (fun _ => q) B := by
  have c := v.contDiffOn.of_le (by norm_num : (1:WithTop ℕ∞) ≤ 2)
  refine ⟨weak_smooth_region v.isOpen c v.div_eq_zero,fun X => ?_⟩
  exact weak_smooth_region v.isOpen ((row_smooth μ q X).comp_contDiffOn c)
    (fun _ hx => row_div v hx μ q X)

/-- In this open core the pressure is the actual charged particle momentum
flux, with both fast and thermal helium included. The tensor identity holds
simultaneously in all directions on almost every point of every time slice. -/
theorem MeteredRun.Undisturbed.core_balance (d : r.Undisturbed)
    (b : VacuumField (core v.R v.z) (v.field H)) (pl : 0 < Λ) {t : ℝ} (ht : t ∈ Icc 0 10) :
    let U := quietCore v (SI.light*Λ)
    EqOn (r.system.E t) 0 U ∧
    VacuumField U (r.system.B t) ∧
    Equilibrium U (permeability ε) (fun _ => 512696.52288) (r.system.B t) ∧
    ∀ᵐ z ∂volume.restrict U, ∀ X Y, r.stressSI t X Y z = 512696.52288*⟪X,Y⟫ := by
  classical
  intro U
  have h := d.vacuum b pl ht
  refine ⟨fun z hz => (d.2 t ht z hz.2).1,h,constant_equilibrium h _ _,?_⟩
  filter_upwards [ae_restrict_mem h.isOpen.measurableSet,ae_restrict_of_ae (r.stress_off_collar ht)]
    with z hz g X Y
  have e : z ∉ collar v (SI.light*Λ) (SI.light*13) :=
    fun bad => hz.2 (cthickening_mono
      (mul_le_mul_of_nonneg_left (by norm_num : (13:ℝ) ≤ 23) light_pos.le) _ bad)
  have i : Dilation.back (SI.light*Λ) z ∈ core v.R v.z := hz.1
  rw [g e X Y,equilibriumStress,TraceVacuum.pressure,piecewise_eq_of_mem _ _ _ i]

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
