/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelPerturbPhysics
public import PlasmaLean.Design.CircularMovingGraphRelSpatialAfterReleasePressure

/-! # The anisotropic launch has the prescribed SI pressure tensor -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric.Perturb
open Fields Set Filter Topology Metric MeasureTheory
open Bath.Burn.Rel Flight Flight.Species Mild

open PlanarCap Column Kernel.Local.Reaction MeteredRun PhaseData CoilControl
open scoped RealInnerProductSpace

variable {D I O : Set Space} {δ Λ : ℝ} {α : Kernel.Preparation} {κ : ℝ}
    (X : Kernel.Zone α κ 1) (Y : Kernel.Zone α κ 0.9)
    (a : Profile D δ)

open Classical in
def reference (X : Kernel.Zone α κ 1) (Y : Kernel.Zone α κ 0.9)
    (I O : Set Space) (z : Space) :=
  if z ∈ I then (inventory X).cell 0 else
    if z ∈ O then (inventory Y).cell 0 else (0 : Cell)

theorem reference_ae (I O : Set Space) (z : Space) :
    ⇑(reference X Y I O z) =ᵐ[Species.μ] fun y => particles X Y 1 I O (z,y) := by
  by_cases h : z ∈ I
  · simp only [reference,particles,h,ite_true]
    exact ((inventory X).cell_ae 0).mono fun y e =>
      e.trans (Pulse.Discrepancy.Exterior.start_value _ y).symm
  by_cases k : z ∈ O
  · simp only [reference,particles,h,k,ite_false,ite_true,one_mul]
    exact ((inventory Y).cell_ae 0).mono fun y e =>
      e.trans (Pulse.Discrepancy.Exterior.start_value _ y).symm
  simp only [reference,particles,h,k,ite_false]
  exact Lp.coeFn_zero _ _ _

theorem Profile.cell_int (z : Space) (u : Cell) :
    Integrable (fun y => (1 + a.weight (z,y)) * u y) Species.μ := by
  have w : Measurable (fun y => 1 + a.weight (z,y)) :=
    measurable_const.add (a.meas.comp (by fun_prop))
  refine (L1.integrable_coeFn u).bdd_mul w.aestronglyMeasurable (c:=1+δ)
    (Eventually.of_forall fun y => ?_)
  exact (norm_add_le ..).trans (add_le_add (norm_one (α:=ℝ)).le (a.bound _))

/-- An actual momentum cell at every position, including on the two cuts. -/
def Profile.cell (a : Profile D δ) (X : Kernel.Zone α κ 1) (Y : Kernel.Zone α κ 0.9)
    (I O : Set Space) (z : Space) : Cell :=
  (a.cell_int z (reference X Y I O z)).toL1 _

theorem Profile.cell_ae (I O : Set Space) (z : Space) :
    ⇑(a.cell X Y I O z) =ᵐ[Species.μ] fun y => a.apply (particles X Y 1 I O) (z,y) := by
  refine (Integrable.coeFn_toL1 (a.cell_int z (reference X Y I O z))).trans ?_
  filter_upwards [reference_ae X Y I O z] with y h
  rw [apply,h]

theorem Profile.phase_cell {w : Total} (d : δ ≤ 1) (h : Agrees X Y I O 1 Λ w) :
    ∀ᵐ z, (fun y => a.modulate d w (z,y)) =ᵐ[Species.μ]
      ⇑(a.cell X Y (Dilation.back Λ ⁻¹' I) (Dilation.back Λ ⁻¹' O) z) := by
  filter_upwards [Measure.ae_ae_of_ae_prod (a.rep d h)] with z hz
  exact EventuallyEq.trans hz (a.cell_ae X Y _ _ z).symm

theorem Moments.pressure {f g : Phase → ℝ} (m : Moments f g) {z : Space} {u v : Cell}
    (r : ⇑u =ᵐ[Species.μ] fun y => f (z,y)) (p : ⇑v =ᵐ[Species.μ] fun y => g (z,y))
    (A B : Space) : charged v A B = charged u A B := by
  have e (i : Fin 6) : component i v A B = component i u A B := by
    rw [component_eq,component_eq]
    refine Eq.trans (integral_congr_ae ?_) (Eq.trans (m.stress z i A B) (integral_congr_ae ?_))
    · filter_upwards [species_ae p i] with y h
      rw [h]
    filter_upwards [species_ae r i] with y h
    rw [h]
  simp only [charged,e]

variable {K : Set Space} {l : ℝ} {j : Jet K 0} {A₀ B₀ D₀ E₀ : AnglePoint → Space}
    (v : TraceVacuum l j A₀ B₀ D₀ E₀)

/-- The pressure is unchanged at every position, for arbitrary test
directions. No isotropy of the perturbed phase density is assumed. -/
theorem Profile.pressure (Λ : ℝ) (A B z : Space) :
    charged (a.cell X Y (Dilation.back Λ ⁻¹' core v.R v.z)
      (Dilation.back Λ ⁻¹' core v.S v.w) z) A B =
    equilibriumStress v Λ A B z := by
  classical
  rw [(a.moments X Y _ _).pressure (reference_ae X Y _ _ z) (a.cell_ae X Y _ _ z)]
  have ht : (0:ℝ) ∈ Icc 0 10 := by constructor <;> norm_num
  unfold equilibriumStress TraceVacuum.pressure reference
  simp only [mem_preimage]
  by_cases e : Dilation.back Λ z ∈ core v.R v.z
  · rw [ite_eq_left e,charged_inventory _ ht,piecewise_eq_of_mem _ _ _ e,mul_one]
  rw [ite_eq_right e,piecewise_eq_of_notMem _ _ _ e]
  by_cases k : Dilation.back Λ z ∈ core v.S v.w
  · rw [ite_eq_left k,charged_inventory _ ht,piecewise_eq_of_mem _ _ _ k]
    ring
  rw [ite_eq_right k,charged_zero,piecewise_eq_of_notMem _ _ _ k,zero_mul]

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric.Perturb
